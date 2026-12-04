-- Prove2me | solution 1 for CatalanHashing.Dynamic.graveyard_window_kernels
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T14:24:44.546905+00:00
-- url     : https://prove2.me/submissions/c21264be-eb6f-4a02-923b-391971ad4d9a

import Theorems.hex_1b.hex_2d.Thm_CatalanHashing_Dynamic_graveyard_component_layout
import Theorems.hex_29.hex_ba.Thm_CatalanHashing_Dynamic_theorem_1_3
import Theorems.hex_14.hex_f7.Thm_CatalanHashing_Dynamic_lemma_4_2
import Theorems.hex_36.hex_91.Thm_CatalanHashing_Dynamic_descriptor_probe_comparison

open MeasureTheory CatalanHashing.Dynamic
open CatalanHashing.Dynamic.BufferedRows CatalanHashing.Dynamic.WindowRouting
open CatalanHashing.Dynamic.WindowKernels CatalanHashing.Dynamic.WindowCharges
open scoped Classical NNReal ENNReal

set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

namespace KernelEstimates
variable {w : ℕ}

local instance prob : IsProbabilityMeasure (omegaMeasure w) := by
  unfold omegaMeasure
  infer_instance

private theorem measurable_canonical (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'
  intro j
  have hf : Measurable fun u : unitInterval => min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) := by fun_prop
  convert hf (measurableSet_singleton j.val) using 1
  ext u
  exact Fin.ext_iff

private theorem arch_observe {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    {β : Type*} [MeasurableSpace β] (f : (ι → Fin m) → Occupancy m ι → β) :
    Measurable fun h : ι → unitInterval => f (fun z => canonical m (h z)) (arch m len h) := by
  let C := ι → Fin m
  let B := ι → ι → Bool
  let homes (h : ι → unitInterval) : C := fun z => canonical m (h z)
  have hc : Measurable homes := measurable_pi_lambda _ (fun z => (measurable_canonical m).comp (measurable_pi_apply z))
  have hk (x : ι) : Measurable fun h => archKey m len h x := by
    let start (v : C) : ℝ := ((runStart len v (v x)).val : ℝ)
    have hs := (measurable_of_finite start).comp hc
    let r (h : ι → unitInterval) := (m : ℝ) * (h x : ℝ) - start (homes h)
    have hr : Measurable r := (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply x))).sub hs
    exact (hr.add measurable_const).ite (measurableSet_lt hr measurable_const) hr
  let cmp (h : ι → unitInterval) : B := fun y z => decide (archKey m len h z ≤ archKey m len h y)
  have hb : Measurable cmp := by
    apply measurable_pi_lambda
    intro y
    apply measurable_pi_lambda
    intro z
    have hs := measurableSet_le (hk z) (hk y)
    change Measurable fun h => decide (archKey m len h z ≤ archKey m len h y)
    have e (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [e] using (measurable_const (a := true)).ite hs (measurable_const (a := false))
  let read (p : C × B) := f p.1 (bottomUp len p.1 ((Finset.univ : Finset ι).toList.mergeSort p.2))
  exact (measurable_of_finite read).comp (hc.prodMk hb)


private theorem draw_keys {ι : Type} [Fintype ι] (f : ι → Key w) (hf : Function.Injective f) :
    MeasurePreserving (fun ω : Omega w => fun i => ω (0,f i)) (omegaMeasure w)
      (Measure.pi fun _ : ι => (volume : Measure unitInterval)) := by
  refine ⟨by fun_prop,?_⟩
  unfold omegaMeasure
  rw [Measure.map_infinitePi_infinitePi_of_inj, Measure.infinitePi_eq_pi]
  intro x y eq
  exact hf (congrArg Prod.snd eq)

private theorem external_draw (s : Finset (Key w)) (k : Key w) (hk : k ∉ s) :
    MeasurePreserving (fun ω : Omega w => ((fun x : s => ω (0,x.val)),ω (0,k)))
      (omegaMeasure w) ((Measure.pi fun _ : s => (volume : Measure unitInterval)).prod volume) := by
  let f : Option s → Key w := fun x => x.elim k Subtype.val
  have inj : Function.Injective f := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (hk ((show k = y.val from he) ▸ y.property)).elim
    | some x =>
      cases y with
      | none => exact (hk ((show x.val = k from he) ▸ x.property)).elim
      | some y => exact congrArg some (Subtype.ext he)
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option s => unitInterval)
  have split : MeasurePreserving e (Measure.pi fun _ => volume)
      ((Measure.pi fun _ : s => volume).prod volume) := by
    apply MeasurePreserving.symm e.symm
    exact ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd (β := fun _ : Option s => unitInterval) (fun _ => volume)⟩
  exact split.comp (draw_keys f inj)

private theorem arch_models {m : ℕ} [NeZero m] (s : LiveSet w) (k : Key w)
    {ε : ℝ} (he : 0<ε) (hhalf : ε<1/2)
    (load_ok : (∑ x : keys s, (residentLength s x : ℝ)) ≤ (1-ε/2)*m) :
    Measurable (fun ω => (archScan m s k ω : ℝ≥0∞)) ∧
    (∫⁻ ω, (archScan m s k ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤
      (if h : k ∈ keys s then ENNReal.ofReal (residentLength s ⟨k,h⟩ / (ε/2))
       else ENNReal.ofReal (1+1/(ε/2))) := by
  let len := residentLength s
  have hn (x : keys s) : 1 ≤ len x := by
    have h := List.length_pos_iff.mpr x.val.property
    change 1 ≤ x.val.val.length + _
    omega
  obtain ⟨_,pos,neg⟩ := theorem_1_3 (ε/2) (by linarith) (by linarith) m len hn load_ok
  let c (h : keys s → unitInterval) := fun x => canonical m (h x)
  by_cases hk : k ∈ keys s
  · let x : keys s := ⟨k,hk⟩
    let F (h : keys s → unitInterval) : ℝ≥0∞ := queryCost len (c h) (arch m len h) (some x) (c h x)
    have hm : Measurable F := arch_observe m len (fun z o => (queryCost len z o (some x) (z x) : ℝ≥0∞))
    have D := draw_keys (fun z : keys s => z.val) Subtype.val_injective
    simp only [archScan,dif_pos hk]
    exact ⟨hm.comp D.measurable, (D.lintegral_comp hm).le.trans (pos x)⟩
  · let F (p : (keys s → unitInterval) × unitInterval) : ℝ≥0∞ :=
      queryCost len (c p.1) (arch m len p.1) none (canonical m p.2)
    let Q (p : (keys s → unitInterval) × Fin m) : ℝ≥0∞ :=
      queryCost len (c p.1) (arch m len p.1) none p.2
    have hmQ : Measurable Q := measurable_from_prod_countable_left (fun j =>
      arch_observe m len (fun z o => (queryCost len z o none j : ℝ≥0∞)))
    let proj (p : (keys s → unitInterval) × unitInterval) := (p.1,canonical m p.2)
    have mp : Measurable proj := measurable_fst.prodMk ((measurable_canonical m).comp measurable_snd)
    have hm : Measurable F := by
      change Measurable (Q ∘ proj)
      exact Measurable.comp (f := proj) (g := Q) hmQ mp
    let get (ω : Omega w) : (keys s → unitInterval) × unitInterval :=
      (fun z => ω (0,z.val),ω (0,k))
    have D : MeasurePreserving get (omegaMeasure w) ((Measure.pi fun _ => volume).prod volume) :=
      external_draw (keys s) k hk
    simp only [archScan,dif_neg hk]
    change Measurable (F ∘ get) ∧ (∫⁻ ω, F (get ω) ∂(omegaMeasure w)) ≤ _
    exact ⟨Measurable.comp (f := get) (g := F) hm D.measurable,
      (D.lintegral_comp hm).le.trans neg⟩

private theorem run_meas {ι : Type} [Fintype ι] (m : ℕ) [NeZero m] (x : ι) :
    Measurable fun h : ι → unitInterval => (runLengthHY m (fun _ : ι => 1) h x : ℝ≥0∞) := by
  classical
  let J := {y : ι // (1:ℕ) ≤ 1}
  let c (h : ι → unitInterval) := fun y : ι => canonical m (h y)
  let cmp (h : ι → unitInterval) := fun y z : J => decide ((h y.val : ℝ) ≤ (h z.val : ℝ))
  have hc : Measurable c := measurable_pi_lambda _ (fun y => (measurable_canonical m).comp (measurable_pi_apply y))
  have hb : Measurable cmp := by
    apply measurable_pi_lambda
    intro y
    apply measurable_pi_lambda
    intro z
    have f (a : J) : Measurable (fun h : ι → unitInterval => (h a.val : ℝ)) := by fun_prop
    have hs := measurableSet_le (f y) (f z)
    have eq (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [eq] using (measurable_const (a := true)).ite hs (measurable_const (a := false))
  let eval (p : (ι → Fin m) × (J → J → Bool)) : ℝ≥0∞ :=
    runLength (Occupied (bottomUp (fun _ : J => 1) (fun y => p.1 y.val)
      ((Finset.univ : Finset J).toList.mergeSort p.2))) (p.1 x)
  have H := (measurable_of_finite eval).comp (hc.prodMk hb)
  simpa [runLengthHY,simpleTableHY,simpleOrder,eval,cmp,c,J,Function.comp_def] using H

private theorem augmented_runs : ∃ C : ℝ≥0, ∀ (w G : ℕ) (_hg : 0 < G) (ds : Finset (Key w)) (k : Key w),
    2*(insert k ds).card ≤ G →
    Measurable (fun ω => (descriptorRun G ds k ω : ℝ≥0∞)) ∧
    (∫⁻ ω, (descriptorRun G ds k ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤ C := by
  obtain ⟨c,H⟩ := lemma_4_2 (1/2) (by norm_num)
  refine ⟨c.toNNReal,?_⟩
  intro w G hg ds k hsize
  letI : NeZero G := ⟨hg.ne'⟩
  let s := insert k ds
  let x : s := ⟨k,Finset.mem_insert_self ..⟩
  have card : (s.card : ℝ) ≤ (1/2)*(G:ℝ) := by
    have hh : 2*(s.card : ℝ) ≤ G := by exact_mod_cast hsize
    linarith
  have bound := (H G s (fun _ => 1) (fun _ => le_rfl) (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_one,mul_one] using card) x).1
  have meas := run_meas G x
  have D := draw_keys (fun y : s => y.val) Subtype.val_injective
  simp only [descriptorRun,dif_pos hg]
  exact ⟨meas.comp D.measurable,(D.lintegral_comp meas).le.trans (by simpa only [Nat.cast_one,mul_one,ENNReal.ofReal] using bound)⟩


private theorem unit_probes : ∃ C : ℝ≥0, ∀ (w G : ℕ) (_hg : 0 < G) (ds : Finset (Key w)) (k : Key w),
    2*(insert k ds).card ≤ G →
    Measurable (fun ω => (descriptorDistance G ds k ω : ℝ≥0∞)) ∧
    (∫⁻ ω, (descriptorDistance G ds k ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤ C := by
  obtain ⟨C,bound⟩ := augmented_runs
  refine ⟨C,?_⟩
  intro w G hg ds k hroom
  letI : NeZero G := ⟨hg.ne'⟩
  have hc : Measurable (fun (ω : Omega w) => fun y : ds => canonical G (ω (0,y.val))) :=
    measurable_pi_lambda _ (fun y => (measurable_canonical G).comp (measurable_pi_apply _))
  let f (p : (ds → Fin G) × Fin G) : ℝ≥0∞ := gap (loadOccupied (fun _ : ds => 1) p.1) p.2
  constructor
  · simp only [descriptorDistance,dif_pos hg]
    let z (ω : Omega w) := ((fun y : ds => canonical G (ω (0,y.val))),canonical G (ω (0,k)))
    have mz : Measurable z := hc.prodMk ((measurable_canonical G).comp (measurable_pi_apply (0,k)))
    change Measurable (f ∘ z)
    exact Measurable.comp (f := z) (g := f) (measurable_of_finite f) mz
  · apply le_trans _ (bound w G hg ds k hroom).2
    apply lintegral_mono
    intro ω
    change (descriptorDistance G ds k ω : ℝ≥0∞) ≤ (descriptorRun G ds k ω : ℝ≥0∞)
    exact_mod_cast (descriptor_probe_comparison ds k ω (by omega : (insert k ds).card < G)).1

private theorem lookup_cons (p : Key w × Value w) (s : LiveSet w) (k : Key w) :
    LiveSet.lookup (p::s) k = if p.1 = k then some p.2 else s.lookup k := by
  by_cases h : p.1 = k <;> simp [LiveSet.lookup,h]

private theorem volume_bound (s : LiveSet w) :
    ∑ x : keys s, residentLength s x ≤ s.volume := by
  let V (s : LiveSet w) (k : Key w) := itemLength k ((s.lookup k).getD [])
  have all (s : LiveSet w) (Z : Finset (Key w)) (hz : Z ⊆ keys s) :
      ∑ k ∈ Z, V s k ≤ s.volume := by
    induction s generalizing Z with
    | nil =>
      have h : Z = ∅ := Finset.subset_empty.mp (by simpa [keys] using hz)
      simp [h,LiveSet.volume]
    | cons p s ih =>
      let R := Z.erase p.1
      have sub : R ⊆ keys s := by
        intro k hk
        have h := Finset.mem_erase.mp hk
        have h' := hz h.2
        simpa [keys,h.1] using h'
      have same : ∑ k ∈ R, V (p::s) k = ∑ k ∈ R, V s k := Finset.sum_congr rfl (fun k hk => by
        simp [V,lookup_cons,Ne.symm (Finset.mem_erase.mp hk).1])
      have bound := ih R sub
      have next : LiveSet.volume (p::s) = itemLength p.1 p.2 + LiveSet.volume s := by simp [LiveSet.volume]
      by_cases mem : p.1 ∈ Z
      · have he := Finset.sum_erase_add Z (V (p::s)) mem
        change (∑ k ∈ R, _) + _ = _ at he
        rw [same] at he
        have val : V (p::s) p.1 = itemLength p.1 p.2 := by simp [V,lookup_cons]
        rw [val] at he
        rw [←he,next,Nat.add_comm]
        exact Nat.add_le_add_left bound _
      · have eq : R = Z := Finset.erase_eq_of_notMem mem
        rw [←eq,same,next]
        omega
  change (∑ x : keys s, V s x.val) ≤ _
  rw [Finset.sum_coe_sort (keys s) (V s)]
  exact all s (keys s) (by rfl)

private theorem window_size {T N : ℕ} {ε : ℝ} (he : ε<1/2)
    (σ : List (Op w)) (hv : Valid N ε σ) (i : ℕ) (hi : i≤σ.length) :
    ((stateAt T σ i).base.volume : ℝ) ≤ (1-ε)*N ∧
    (stateAt T σ i).deleted.card ≤ rebuildPrefix σ i % T := by
  induction i with
  | zero =>
    simp [stateAt,fresh,LiveSet.volume,rebuildPrefix,mul_nonneg (by linarith : 0≤1-ε) (Nat.cast_nonneg N)]
  | succ i ih =>
    have lt : i < σ.length := by omega
    obtain ⟨hbase,hold⟩ := ih lt.le
    have next : rebuildPrefix σ (i+1) = rebuildPrefix σ i + σ[i].rebuildWords := by
      simp [rebuildPrefix,Finset.sum_range_succ,List.getElem?_eq_getElem lt]
    simp only [stateAt,List.getElem?_eq_getElem lt]
    split
    next same =>
      have eq : rebuildPrefix σ (i+1) % T = rebuildPrefix σ i % T + σ[i].rebuildWords := by
        unfold rebuildEpoch at same
        have a := Nat.mod_add_div (rebuildPrefix σ i) T
        have z := Nat.mod_add_div (rebuildPrefix σ (i+1)) T
        rw [←same] at z
        omega
      rw [eq]
      cases h : σ[i] with
      | query k => exact ⟨hbase,by simpa [ordinary,Op.rebuildWords] using hold⟩
      | insert k v => exact ⟨hbase,hold.trans (Nat.le_add_right ..)⟩
      | delete k =>
        have hh := Finset.card_insert_le k (stateAt T σ i).deleted
        have hk := List.length_pos_iff.mpr k.property
        refine ⟨hbase,?_⟩
        simp only [ordinary,Op.rebuildWords]
        omega
    next => exact ⟨(hv i lt).2,Nat.zero_le _⟩

private theorem item_pos (k : Key w) (v : Value w) : (1:ℝ) ≤ itemLength k v := by
  have h := List.length_pos_iff.mpr k.property
  exact_mod_cast (show 1 ≤ k.val.length+v.length by omega)

private theorem query_weight (δ : ℝ) (hd : 0<δ) (k : Key w) (v : Value w) :
    (itemLength k v : ℝ) ≤ itemLength k v * logC (itemLength k v) ^ (1+δ) :=
  le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_max_left _ _) (by linarith))

private theorem unit_budget {ε δ : ℝ} (he : 0<ε) (hd : 0<δ)
    (s : LiveSet w) (op : Op w) (ha : OpAdmissible s op) :
    1/ε ≤ budget ε δ s op := by
  cases op with
  | insert k v => exact div_le_div_of_nonneg_right ((item_pos k v).trans (query_weight δ hd k v)) he.le
  | query k =>
    cases h : s.lookup k with
    | none => simp [budget,h]
    | some v => simpa [budget,h] using div_le_div_of_nonneg_right (item_pos k v) he.le
  | delete k =>
    cases h : s.lookup k with
    | none => simp [OpAdmissible,h] at ha
    | some v =>
      simpa [budget,h] using div_le_div_of_nonneg_right ((item_pos k v).trans (query_weight δ hd k v)) he.le

private theorem static_bound {ε δ : ℝ} {m : ℕ} (hm : 0 < m) (he : 0<ε) (half : ε<1/2)
    (hd : 0<δ) (r : Overlay w) (s : LiveSet w) (op : Op w) (ha : OpAdmissible s op)
    (load_ok : (r.base.volume : ℝ) ≤ (1-ε/2)*m) :
    Measurable (fun ω => (staticCharge m r s op ω : ℝ≥0∞)) ∧
    (∫⁻ ω, (staticCharge m r s op ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤
      3 * ENNReal.ofReal (budget ε δ s op) := by
  letI : NeZero m := ⟨hm.ne'⟩
  have mass : (∑ x : keys r.base, (residentLength r.base x : ℝ)) ≤ (1-ε/2)*m :=
    le_trans (by exact_mod_cast volume_bound r.base) load_ok
  have unit := unit_budget he hd s op ha
  have neg : 1+1/(ε/2) ≤ 3*budget ε δ s op := by
    have h1 : (1:ℝ) ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
    rw [show 1/(ε/2) = 2*(1/ε) by ring]
    linarith
  have lift (z : ℝ) (hz : z ≤ 3*budget ε δ s op) :
      ENNReal.ofReal z ≤ 3 * ENNReal.ofReal (budget ε δ s op) := by
    simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)] using ENNReal.ofReal_le_ofReal hz
  have common (k : Key w)
      (cost : ∀ v, s.lookup k = some v → itemLength k v / ε ≤ budget ε δ s op) :
      Measurable (fun ω => ((if k ∉ keys r.base ∨ r.base.lookup k = s.lookup k then
          archScan m r.base k ω else 0 : ℕ) : ℝ≥0∞)) ∧
      (∫⁻ ω, ((if k ∉ keys r.base ∨ r.base.lookup k = s.lookup k then archScan m r.base k ω else 0 : ℕ) : ℝ≥0∞)
        ∂(omegaMeasure w)) ≤ 3 * ENNReal.ofReal (budget ε δ s op) := by
    by_cases use : k ∉ keys r.base ∨ r.base.lookup k = s.lookup k
    · simp only [if_pos use]
      obtain ⟨meas,est⟩ := arch_models r.base k he half mass
      refine ⟨meas,est.trans ?_⟩
      split
      next hk =>
        have eq := use.resolve_left (not_not.mpr hk)
        have has : (r.base.lookup k).isSome := by
          have kk : k ∈ r.base.map Prod.fst := by simpa [keys] using hk
          obtain ⟨p,hp,ep⟩ := List.mem_map.mp kk
          simpa [LiveSet.lookup,List.isSome_find?] using
            (show ∃ a ∈ r.base, a.1 = k from ⟨p,hp,ep⟩)
        cases hv : r.base.lookup k with
        | none => simp [hv] at has
        | some v =>
          apply lift
          have hh := cost v (eq.symm.trans hv)
          simp only [residentLength,hv,Option.getD_some]
          rw [show (itemLength k v : ℝ)/(ε/2) = 2*(itemLength k v / ε) by ring]
          have hp := div_pos (one_pos : (0:ℝ)<1) he
          linarith
      next => exact lift _ neg
    · simp [use]
  simp only [staticCharge,dif_pos hm]
  cases op with
  | insert => simp
  | query k => exact common k (fun v hv => by simp [budget,hv])
  | delete k => exact common k (fun v hv => by simpa [budget,hv] using div_le_div_of_nonneg_right (query_weight δ hd k v) he.le)

private theorem bind_eval {α γ : Type} (d : Draw w α) (k : α → Draw w γ) (ω : Omega w) :
    (d.bind k).eval ω = (k (d.eval ω)).eval ω := by
  induction d with
  | pure => rfl
  | sample s k ih => exact ih _

private theorem first_bound {M b : ℕ} (inspect : List (Cell w b) → Draw w (Evidence w))
    (m : Memory M w b) (ω : Omega w) (rows : List (List (Fin M))) (seen : List (Cell w b))
    (n : ℕ) (ready : ∀ h : n < (prefixes m rows seen).length,
      ((inspect (prefixes m rows seen)[n]).eval ω).decision.isSome) :
    ((firstDecision inspect m rows seen).eval ω).2.2 ≤ n+1 := by
  induction rows generalizing n seen with
  | nil => exact Nat.zero_le _
  | cons is rest ih =>
    let now := seen ++ is.map m
    cases h : ((inspect now).eval ω).decision with
    | some a => simp [firstDecision,bind_eval,← show now = seen ++ is.map m from rfl,h,Draw.eval]
    | none =>
      cases n with
      | zero =>
        have bad := ready (by simp [prefixes])
        change ((inspect now).eval ω).decision.isSome at bad
        simp [h] at bad
      | succ n =>
        have bound := ih now n (fun hx => ready (by simpa only [prefixes,List.length_cons,Nat.succ_lt_succ_iff] using hx))
        simpa only [firstDecision,bind_eval,← show now = seen ++ is.map m from rfl,h,Draw.eval,
          Nat.add_le_add_iff_right] using bound

private theorem widen {G S t a u a' u' : ℕ} {X : Finset (Fin (slots G S))}
    (h : Covered G S t a u X) (ha : a≤a') (hu : u≤u') : Covered G S t a' u' X := by
  intro x hx
  rcases h x hx with ⟨d,hd,e⟩ | ⟨d,hd,l,e⟩
  · exact Or.inl ⟨d,hd.trans_le ha,e⟩
  · exact Or.inr ⟨d,hd.trans_le hu,l,e⟩

private theorem decide_ready (e : Evidence w) (ins old : Answer w) (hs : e.agrees ins old)
    (hi : e.inserted.isSome)
    (ho : ins = none → e.resident.isSome ∨ (e.clear && e.descriptorHit) = true) :
    e.decision.isSome := by
  cases h : e.inserted with
  | none => simp [h] at hi
  | some a =>
    cases a with
    | some v => simp [Evidence.decision,h]
    | none =>
      rcases ho (hs.1 _ h).symm with hr | hd
      · simp only [Evidence.decision,h]
        split
        · rfl
        · exact hr
      · simp [Evidence.decision,h,hd]

private theorem assemble {G S b : ℕ} (P : Tables G S w b) (H : ℕ) (hm : 0<slots G S)
    (T B : ℕ) (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length) (a u β J : ℕ)
    (cert : ∀ k, σ[i] = .query k → certificatesAt P H hm T B σ ω i k)
    (data : componentAt P H hm T B σ ω i a u β J) :
    budgetAt P H hm T B σ ω i (a+(β+J+1)*H) (u+(β+J+1)) := by
  unfold budgetAt stepBudget
  unfold componentAt at data
  dsimp only at data ⊢
  cases eq : σ[i] with
  | insert k v =>
    simp only [eq] at data
    obtain ⟨t,ht,h⟩ := data
    exact ⟨t,ht,widen h (Nat.add_le_add_left (Nat.mul_le_mul_right H (by omega)) a) (by omega)⟩
  | delete k =>
    simp only [eq] at data
    obtain ⟨t,ht,h⟩ := data
    exact ⟨t,ht,widen h (Nat.add_le_add_left (Nat.mul_le_mul_right H (by omega)) a) (by omega)⟩
  | query k =>
    simp only [eq] at data
    obtain ⟨maintenance,both⟩ := data
    have sound := (cert k eq).1
    have bnd := first_bound (m := _) (ω := ω) (n := β+J) (seen := []) (inspect := _) (rows := _) (by
      intro hn
      obtain ⟨ins,old⟩ := both (β+J) hn
      have ei := ins (by omega)
      have es := sound _ (List.getElem_mem hn)
      exact decide_ready _ _ _ es ei (fun hz => old hz (by omega)))
    exact ⟨(Nat.mul_le_mul_right H bnd).trans (Nat.le_add_left ..),
      bnd.trans (Nat.le_add_left ..),widen maintenance (Nat.le_add_right ..) (Nat.le_add_right ..)⟩

private theorem compare_nat (a u β F H x d : ℕ) :
    let J := F*(x/H+d+1)
    a+(β+J+1)*H+1+H*(u+(β+J+1)+1) ≤
      2*(a+1+H*(u+β+1)) + 2*(F+1)*(x+H*(d+1)) := by
  dsimp only
  have h := Nat.div_mul_le_self x H
  have scaled := Nat.mul_le_mul_left F h
  nlinarith only [scaled, Nat.zero_le (H*d), Nat.zero_le x, Nat.zero_le a,
    Nat.zero_le H, Nat.zero_le (H*u), Nat.zero_le (2*H*d)]

private theorem extra_bound {ε δ : ℝ} (he : 0<ε) (half : ε<1/2) (hd : 0<δ)
    (G S T N : ℕ) (hg : 0 < G) (hs : 0<S) (ht : 0<T) (lo : 64*T ≤ G)
    (σ : List (Op w)) (hv : Valid N ε σ)
    (density : (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ)) (i : Fin σ.length) (C : ℝ≥0)
    (runB : ∀ (ds : Finset (Key w)) (k : Key w), 2*(insert k ds).card ≤ G →
      Measurable (fun ω => (descriptorDistance G ds k ω : ℝ≥0∞)) ∧
      (∫⁻ ω, (descriptorDistance G ds k ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤ C) :
    let r := stateAt T σ i
    let op := σ[i]
    let extra (ω : Omega w) : ℝ≥0∞ :=
      (staticCharge (G*S) r (liveBefore σ i) op ω : ℝ≥0∞) +
      (⌈1/ε⌉₊ : ℝ≥0∞)*((descriptorDistance G (records r) (opKey op) ω : ℝ≥0∞)+1)
    Measurable extra ∧ (∫⁻ ω, extra ω ∂(omegaMeasure w)) ≤
      (3+2*((C : ℝ≥0∞)+1))*ENNReal.ofReal (budget ε δ (liveBefore σ i) op) := by
  dsimp only
  let r := stateAt T σ i
  have size := window_size (T:=T) half σ hv i i.isLt.le
  have recs : (records r).card ≤ r.deleted.card := Finset.card_le_card Finset.inter_subset_left
  have hsize : 2*(insert (opKey σ[i]) (records r)).card ≤ G := by
    have h := Finset.card_insert_le (opKey σ[i]) (records r)
    have z := Nat.mod_lt (rebuildPrefix σ i) ht
    have card : r.deleted.card ≤ rebuildPrefix σ i % T := size.2
    omega
  obtain ⟨dm,db⟩ := runB _ _ hsize
  obtain ⟨sm,sb⟩ := static_bound (Nat.mul_pos hg hs) he half hd r (liveBefore σ i) σ[i]
    (hv i i.isLt).1 (size.1.trans density)
  let B := ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i])
  have Hbound : (⌈1/ε⌉₊ : ℝ≥0∞) ≤ 2*B := by
    have hu := unit_budget he hd _ _ (hv i i.isLt).1
    have hh := Nat.ceil_lt_add_one (a:=1/ε) (by positivity)
    have one : (1:ℝ) ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
    change 1/ε ≤ budget ε δ (liveBefore σ i) σ[i] at hu
    have rel : (⌈1/ε⌉₊ : ℝ) ≤ 2 * budget ε δ (liveBefore σ i) σ[i] := by linarith
    simpa [B,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] using ENNReal.ofReal_le_ofReal rel
  have mm := dm.add (measurable_const (a := (1:ℝ≥0∞)))
  refine ⟨sm.add (measurable_const.mul mm),?_⟩
  rw [lintegral_add_left sm,lintegral_const_mul' _ _ (by simp),lintegral_add_right _ (measurable_const (a := (1:ℝ≥0∞)))]
  simp only [lintegral_const,measure_univ,mul_one]
  calc
    _ ≤ 3*B+(2*B)*((C:ℝ≥0∞)+1) := add_le_add sb (mul_le_mul' Hbound (add_le_add_left db 1))
    _ = _ := by dsimp [B]; ring

end KernelEstimates
open KernelEstimates

theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 4096 ≤ L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1/2 → (L : ℝ) < ε*N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
      ∀ G S : ℕ, ∀ powG : (∃ k : ℕ, G = 2^k), 0 < S →
        64 * ⌈ε*N/L⌉₊ ≤ G → G ≤ 128 * ⌈ε*N/L⌉₊ →
        slots G S ≤ N → (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) →
        ∃ P : Tables G S w (b+2),
          let hm : 0 < slots G S := by
            unfold slots
            obtain ⟨k,rfl⟩ := powG
            positivity
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ᵐ ω ∂(omegaMeasure w), ∀ i : Fin σ.length, ∀ k : Key w, σ[i] = .query k →
              certificatesAt P ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i k) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε*N/L⌉₊ σ e
              64 * (∑ i ∈ I, σ[i].rebuildWords) ≤ G →
              ∃ a u : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I,
                  ω ∉ bad N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) →
                    budgetAt P ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i (a i ω) (u i ω)) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (goodCharge N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) ω
                    (a i ω + 1 + ⌈1 / ε⌉₊ * (u i ω + 1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  intro δ hd
  obtain ⟨C,runC⟩ := unit_probes
  obtain ⟨A,L,cw,b,cg,F,hL,h⟩ := graveyard_component_layout δ hd
  let K : ℝ≥0 := 2*((F:ℝ≥0)+1)
  let V : ℝ≥0 := 3+2*(C+1)
  refine ⟨2*A+K*V,L,cw,b,cg,hL,?_⟩
  intro N hN ε he half large w hw G S powG hS lo hi cap density
  have hg : 0 < G := by obtain ⟨k,rfl⟩ := powG; positivity
  have hm : 0<slots G S := by unfold slots; positivity
  let T := ⌈ε*N/L⌉₊
  let B := globalAllowance N cg
  let H := ⌈1/ε⌉₊
  have ht : 0<T := by
    apply Nat.ceil_pos.mpr
    exact div_pos (mul_pos he (by exact_mod_cast hN)) (by exact_mod_cast (by omega : 0<L))
  obtain ⟨P,spec⟩ := h N hN ε he half large w hw G S powG hS lo hi cap density
  refine ⟨P,?_⟩
  intro hm' σ hv
  obtain ⟨cert,windows⟩ := spec σ hv
  refine ⟨cert,?_⟩
  intro e I hvol
  obtain ⟨a,u,β,component,small⟩ := windows e hvol
  let r (i : Fin σ.length) := stateAt T σ i
  let x (i : Fin σ.length) (ω : Omega w) := staticCharge (G*S) (r i) (liveBefore σ i) σ[i] ω
  let d (i : Fin σ.length) (ω : Omega w) := descriptorDistance G (records (r i)) (opKey σ[i]) ω
  let J (i : Fin σ.length) (ω : Omega w) := deadline G S H F (r i) (liveBefore σ i) σ[i] ω
  let n (i : Fin σ.length) (ω : Omega w) := β i ω + J i ω + 1
  refine ⟨fun i ω => a i ω + n i ω*H,fun i ω => u i ω + n i ω,?_,?_⟩
  · filter_upwards [cert,component] with ω qc bc
    intro i hi good
    exact assemble P H hm T B σ ω i _ _ _ _ (qc i) (bc i hi good)
  · let extra (i : Fin σ.length) (ω : Omega w) : ℝ≥0∞ :=
      (x i ω : ℝ≥0∞) + H*((d i ω : ℝ≥0∞)+1)
    let buf (i : Fin σ.length) (ω : Omega w) : ℝ≥0∞ := goodCharge N (keys (r i).base) ω
      (a i ω+1+H*(u i ω+β i ω+1))
    let budget' (i : Fin σ.length) := ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i])
    have facts (i : Fin σ.length) : Measurable (extra i) ∧
        (∫⁻ ω, extra i ω ∂(omegaMeasure w)) ≤ (V : ℝ≥0∞)*budget' i := by
      simpa only [V,ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_one,ENNReal.coe_ofNat] using
        extra_bound he half hd G S T N hg hS ht lo σ hv density i C (runC w G hg)
    change (∫⁻ ω, ∑ i ∈ I, (goodCharge N (keys (r i).base) ω
      (a i ω+n i ω*H+1+H*(u i ω+n i ω+1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤ _
    calc
      _ ≤ ∫⁻ ω, 2*(∑ i ∈ I, buf i ω)+(K:ℝ≥0∞)*(∑ i ∈ I, extra i ω) ∂(omegaMeasure w) := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases bad' : ω ∈ bad N (keys (r i).base)
        · simp [goodCharge,bad']
        · simp only [buf,goodCharge,if_neg bad',extra,K,ENNReal.coe_mul,ENNReal.coe_add,
            ENNReal.coe_one,ENNReal.coe_ofNat,ENNReal.coe_natCast]
          exact_mod_cast compare_nat (a i ω) (u i ω) (β i ω) F H (x i ω) (d i ω)
      _ ≤ 2*((A:ℝ≥0∞)*∑ i ∈ I, budget' i) +
          (K:ℝ≥0∞)*((V:ℝ≥0∞)*∑ i ∈ I, budget' i) := by
        have me := I.measurable_fun_sum (fun i _ => (facts i).1)
        have me' : Measurable (fun ω => (K:ℝ≥0∞)*(∑ i ∈ I, extra i ω)) := measurable_const.mul me
        rw [lintegral_add_right _ me',lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by simp),lintegral_finsetSum I (fun i _ => (facts i).1)]
        apply add_le_add (mul_le_mul' le_rfl small)
        apply mul_le_mul' le_rfl
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => (facts i).2)
      _ = _ := by push_cast; ring

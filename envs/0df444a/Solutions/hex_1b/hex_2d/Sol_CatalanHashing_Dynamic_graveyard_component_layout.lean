-- Prove2me | solution 1 for CatalanHashing.Dynamic.graveyard_component_layout
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T14:42:32.49663+00:00
-- url     : https://prove2.me/submissions/c0a80a96-7870-4a94-b431-868f401e8e25

import Theorems.hex_11.hex_7f.Thm_CatalanHashing_Dynamic_resident_perfect_seed
import Theorems.hex_07.hex_c0.Thm_CatalanHashing_Dynamic_resident_deletion_prefix
import Theorems.hex_36.hex_91.Thm_CatalanHashing_Dynamic_descriptor_probe_comparison
import Theorems.hex_99.hex_52.Thm_CatalanHashing_Dynamic_graveyard_resident_buffer_storage

open MeasureTheory CatalanHashing.Dynamic
open WindowRouting WindowKernels WindowCharges ResidentOverlay ResidentSeed BufferedRows
open scoped NNReal ENNReal
namespace ReaderLayout
variable {w : ℕ}
private theorem bind_eval {α γ : Type} (d : Draw w α) (k : α → Draw w γ) (ω : Omega w) :
    (d.bind k).eval ω = (k (d.eval ω)).eval ω := by
  induction d with
  | pure => rfl
  | sample s k ih => exact ih _

private theorem inspect_eq {G S b : ℕ} (C : Core G S w b) (H : ℕ) (k : Key w) (g t xs) (ω : Omega w) :
    (((C.tables H).inspect k g t xs).eval ω) =
      evidence G (g.head?.getD 0) k (fourth H xs) ((C.inspect k g t xs).eval ω) := by
  simp [Core.tables,bind_eval,Draw.eval]

private theorem counts (s : LiveSet w) :
    (keys s).card ≤ s.volume ∧ ∀ k ∈ keys s, k.val.length ≤ s.volume := by
  induction s with
  | nil => simp [keys, LiveSet.volume]
  | cons p s ih =>
    have pos := List.length_pos_iff.mpr p.1.property
    have ins : keys (p::s) = insert p.1 (keys s) := by simp [keys]
    have vol : LiveSet.volume (p::s) = p.1.val.length + p.2.length + LiveSet.volume s := by
      simp [LiveSet.volume,itemLength]
    rw [ins,vol]
    constructor
    · have := Finset.card_insert_le p.1 (keys s)
      omega
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · omega
      · have := ih.2 k h
        omega

private theorem snapshot_volume {T N : ℕ} {ε : ℝ} (he : 0 < ε) (σ : List (Op w))
    (hv : Valid N ε σ) (i : ℕ) (hi : i ≤ σ.length) : (stateAt T σ i).base.volume ≤ N := by
  induction i with
  | zero => simp [stateAt,fresh,LiveSet.volume]
  | succ i ih =>
    have lt : i < σ.length := by omega
    simp only [stateAt,List.getElem?_eq_getElem lt]
    split
    · cases σ[i] <;> exact ih lt.le
    · have load := (hv i lt).2
      change (liveBefore σ (i+1)).volume ≤ N
      exact_mod_cast (show ((liveBefore σ (i+1)).volume : ℝ) ≤ N by
        nlinarith [mul_nonneg he.le (Nat.cast_nonneg N)])

private theorem width {cw N w : ℕ} (n : 1 < N)
    (hw : ((cw+4 : ℕ) : ℝ)*Real.logb 2 N ≤ w) :
    (cw : ℝ)*Real.logb 2 N ≤ w ∧ 0 < w ∧ N*N*N < 2^w := by
  have nr : (1:ℝ) < N := by exact_mod_cast n
  have lg := Real.logb_pos (by norm_num : (1:ℝ)<2) nr
  push_cast at hw
  have a : (cw:ℝ)*Real.logb 2 N ≤ w := by nlinarith
  have pw : 0 < (w:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg cw : (0:ℝ)≤cw) lg.le]
  have small : Real.logb 2 ((N:ℝ)^3) < w := by
    rw [Real.logb_pow]
    norm_num
    nlinarith [mul_nonneg (Nat.cast_nonneg cw : (0:ℝ)≤cw) lg.le]
  have bound := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity : 0<(N:ℝ)^3)).mp small
  rw [Real.rpow_natCast] at bound
  exact ⟨a,by exact_mod_cast pw,by simpa [pow_succ] using (show N^3 < 2^w by exact_mod_cast bound)⟩

private theorem snap_count {M b : ℕ} (m : Memory M w b) (rs) (xs) :
    (prefixes m rs xs).length = rs.length := by
  induction rs generalizing xs <;> simp [prefixes, *]

private theorem decide_done {e : Evidence w} (ins : e.inserted.isSome)
    (other : e.resident.isSome ∨ (e.clear && e.descriptorHit) = true) : e.decision.isSome := by
  cases h : e.inserted with
  | none => simp [h] at ins
  | some a =>
    cases a with
    | some v => simp [Evidence.decision,h]
    | none =>
      simp only [Evidence.decision,h]
      split <;> simp_all

private theorem facts {G S b H T B : ℕ} [NeZero G] (C : Core G S w b)
    (hm : 0 < slots G S) (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length) (k : Key w)
    (image : rawAt C H hm T B σ ω i k)
    (seedOk : Set.InjOn (fingerprint (seedFor (keys (stateAt T σ i).base))) (keys (stateAt T σ i).base : Set _))
    (hS : 0 < S) :
    let s := C.snapshot H hm T B σ ω i k
    let r := stateAt T σ i
    ∀ j (hj : j < s.2.2.length),
      let v := (C.inspect k s.1 s.2.1 s.2.2[j]).eval ω
      let e := ((C.tables H).inspect k s.1 s.2.1 s.2.2[j]).eval ω
      e.agrees (r.inserted k) (rawFiltered r k) ∧
      ((G ≤ j+1 ∨ descriptorDistance G (records r) k ω ≤ j) →
        (k ∉ records r → v.2.isSome) →
        e.resident.isSome ∨ (e.clear && e.descriptorHit) = true) ∧
      (G*S ≤ j+1 → e.decision.isSome) := by
  classical
  let s := C.snapshot H hm T B σ ω i k
  let r := stateAt T σ i
  obtain ⟨hs,room,occ,placed,views⟩ := image
  have unique : Set.InjOn (fingerprint (s.1.head?.getD 0)) (keys r.base : Set _) := by
    by_cases h : r.base = []
    · simp [h,keys]
    · have eq : s.1.head?.getD 0 = seedFor (keys r.base) := hs h
      rw [eq]
      exact seedOk
  dsimp only
  intro j hj
  obtain ⟨hv,hi,hr,last⟩ := views j hj
  let v := (C.inspect k s.1 s.2.1 s.2.2[j]).eval ω
  let e := ((C.tables H).inspect k s.1 s.2.1 s.2.2[j]).eval ω
  have eq : e = evidence (b:=b) G (s.1.head?.getD 0) k
      (view r occ (s.1.head?.getD 0) (canonical G (ω (0,k))) (j+1)) v := by
    exact (inspect_eq C H k s.1 s.2.1 s.2.2[j] ω).trans (congrArg (fun a => evidence G _ k a v) hv)
  have rule := resident_deletion_prefix (b:=b) unique (fun z => canonical G (ω (0,z)))
    occ placed k (j+1) v hi hr
  have dist := (descriptor_probe_comparison (records r) k ω room).2 occ placed
  change e.agrees _ _ ∧ _ ∧ _
  have ready (h : G ≤ j+1 ∨ descriptorDistance G (records r) k ω ≤ j)
      (done : k ∉ records r → v.2.isSome) :
      e.resident.isSome ∨ (e.clear && e.descriptorHit) = true := by
    rw [eq]
    apply rule.2 _ done
    simpa [dist,Nat.lt_succ_iff] using h
  refine ⟨eq ▸ rule.1,ready,?_⟩
  intro full
  have inG : G ≤ j+1 := (Nat.le_mul_of_pos_right G hS).trans full
  exact decide_done (e:=e) (by rw [eq]; exact (last full).1) (ready (Or.inl inG) (last full).2)

private theorem certify {G S b H T B : ℕ} [NeZero G] (C : Core G S w b)
    (hm : 0 < slots G S) (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length) (k : Key w)
    (image : rawAt C H hm T B σ ω i k)
    (seedOk : Set.InjOn (fingerprint (seedFor (keys (stateAt T σ i).base))) (keys (stateAt T σ i).base : Set _))
    (hS : 0 < S) : certificatesAt (C.tables H) H hm T B σ ω i k := by
  let s := C.snapshot H hm T B σ ω i k
  let e := fun cells => ((C.tables H).inspect k s.1 s.2.1 cells).eval ω
  let r := stateAt T σ i
  change (∀ cells ∈ s.2.2, (e cells).agrees (r.inserted k) (rawFiltered r k)) ∧
    (_ ∨ ∃ cells ∈ s.2.2, (e cells).decision.isSome)
  have f := facts C hm σ ω i k image seedOk hS
  constructor
  · intro cells hc
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (f j hj).1
  · right
    have len : s.2.2.length = G*S := by simp [s,Core.snapshot,snap_count]
    have hg : 0 < G*S := Nat.mul_pos (NeZero.pos _) hS
    have j : G*S-1 < s.2.2.length := by omega
    exact ⟨_,List.getElem_mem j,(f _ j).2.2 (by omega)⟩

private theorem compare {G S b H T B : ℕ} [NeZero G] (C : Core G S w b)
    (hm : 0 < slots G S) (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length)
    (image : ∀ k, σ[i] = .query k → rawAt C H hm T B σ ω i k)
    (seedOk : Set.InjOn (fingerprint (seedFor (keys (stateAt T σ i).base))) (keys (stateAt T σ i).base : Set _))
    (hS : 0 < S) {a u β F : ℕ} (hF : 1 ≤ F) (cost : rawCostAt C H hm T B σ ω i a u β F) :
    componentAt (C.tables H) H hm T B σ ω i a u β
      (deadline G S H F (stateAt T σ i) (liveBefore σ i) σ[i] ω) := by
  cases hop : σ[i] with
  | insert k v => simpa only [componentAt,rawCostAt,hop] using cost
  | delete k => simpa only [componentAt,rawCostAt,hop] using cost
  | query k =>
    simp only [componentAt,hop] 
    simp only [rawCostAt,hop] at cost
    refine ⟨cost.1,?_⟩
    intro j hj
    have times := cost.2 j hj
    have f := (facts C hm σ ω i k (image k hop) seedOk hS j hj).2.1
    constructor
    · intro h
      rw [inspect_eq]
      exact times.1 h
    · intro no late
      let d := descriptorDistance G (records (stateAt T σ i)) k ω
      let z := staticCharge (G*S) (stateAt T σ i) (liveBefore σ i) (.query k) ω / H
      change F * (z+d+1) ≤ j at late
      have le : d ≤ F*(z+d+1) := by
        calc
          d ≤ z+d+1 := (Nat.le_add_left d z).trans (Nat.le_succ _)
          _ = 1*(z+d+1) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ hF
      have le' : F*(z+1) ≤ F*(z+d+1) := Nat.mul_le_mul_left F (by omega)
      exact f (Or.inr (le.trans late)) (fun nr => (times.2 no nr) (le'.trans late))
end ReaderLayout

open ReaderLayout
theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg F : ℕ, 4096 ≤ L ∧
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
              ∃ a u β : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I,
                  ω ∉ bad N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) →
                    componentAt P ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i
                      (a i ω) (u i ω) (β i ω)
                      (deadline G S ⌈1/ε⌉₊ F (stateAt ⌈ε*N/L⌉₊ σ i)
                        (liveBefore σ i) σ[i] ω)) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (goodCharge N (keys (stateAt ⌈ε*N/L⌉₊ σ i).base) ω
                    (a i ω + 1 + ⌈1/ε⌉₊ * (u i ω + β i ω + 1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by

  intro δ hd
  obtain ⟨A,L,cw,b,cg,F,hL,hF,raw⟩ := graveyard_resident_buffer_storage δ hd
  refine ⟨A,L,cw+4,b,cg,F,hL,?_⟩
  intro N hN ε he half large w hw G S pow hS lo hi cap density
  have n : 1 < N := by
    by_contra! h
    have one : N = 1 := by omega
    rw [one,Nat.cast_one,mul_one] at large
    have big : (4096:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  obtain ⟨cwBound,wp,capacity⟩ := width n hw
  letI : NeZero G := ⟨by obtain ⟨p,rfl⟩ := pow; positivity⟩
  obtain ⟨C,impl⟩ := raw N hN ε he half large w cwBound G S pow hS lo hi cap density
  refine ⟨C.tables ⌈1/ε⌉₊,?_⟩
  dsimp only
  intro σ hv
  obtain ⟨images,windows⟩ := impl σ hv
  let T := ⌈ε*N/L⌉₊
  have goodSeed (i : Fin σ.length) :
      Set.InjOn (fingerprint (seedFor (keys (stateAt T σ i).base))) (keys (stateAt T σ i).base : Set _) := by
    let s := (stateAt T σ i).base
    have vn : s.volume ≤ N := snapshot_volume he σ hv i i.isLt.le
    obtain ⟨size,lens⟩ := counts s
    exact resident_perfect_seed (n:=N) wp _ (fun k hk => (lens k hk).trans vn)
      ((Nat.mul_le_mul_right N (Nat.mul_le_mul (size.trans vn) (size.trans vn))).trans_lt capacity)
  constructor
  · filter_upwards [images] with ω ok
    intro i k hk
    exact certify C _ σ ω i k (ok i k hk) (goodSeed i) hS
  · intro epoch hs
    obtain ⟨a,u,β,hcost,av⟩ := windows epoch hs
    refine ⟨a,u,β,?_,av⟩
    filter_upwards [images,hcost] with ω image cost
    intro i hi hb
    exact compare C _ σ ω i (image i) (goodSeed i) hS hF (cost i hi hb)

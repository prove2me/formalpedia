-- Prove2me | solution 1 for ExPostPrivacy.laplace_extension
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:17:37.055995+00:00
-- url     : https://prove2.me/submissions/a85f40be-5a46-4f6b-842d-ae805218c56d

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory ExPostPrivacy Finset Preorder
open scoped ENNReal NNReal ProbabilityTheory

private theorem extension {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (ν : ℕ → Measure (ℕ → X)) [∀ n, IsProbabilityMeasure (ν n)]
    (hc : ∀ n, (ν n).map (frestrictLe (π := fun _ : ℕ => X) n) =
       (ν (n+1)).map (frestrictLe (π := fun _ : ℕ => X) n)) :
    ∃ μ : Measure (ℕ → X), IsProbabilityMeasure μ ∧ ∀ n,
      μ.map (frestrictLe (π := fun _ : ℕ => X) n) =
        (ν n).map (frestrictLe (π := fun _ : ℕ => X) n) := by
  let F := fun n => frestrictLe (π := fun _ : ℕ => X) n
  let x := fun n (w : ℕ → X) => w n
  have mF (n : ℕ) : Measurable (F n) := measurable_frestrictLe n
  have mx (n : ℕ) : Measurable (x n) := measurable_pi_apply n
  let μ₀ := (ν 0).map (x 0)
  have h₀ : IsProbabilityMeasure μ₀ := Measure.isProbabilityMeasure_map (mx 0).aemeasurable
  let κ := fun n => condDistrib (x (n+1)) (F n) (ν (n+1))
  have hk (n : ℕ) : IsMarkovKernel (κ n) := by unfold κ;infer_instance
  let μ := Kernel.trajMeasure (X := fun _ => X) μ₀ κ
  have hμ : IsProbabilityMeasure μ := by unfold μ;infer_instance
  refine ⟨μ,hμ,?_⟩
  intro n
  induction n with
  | zero =>
    unfold μ Kernel.trajMeasure μ₀
    rw [Measure.map_comp _ _ (measurable_frestrictLe _),Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp,Measure.map_map (by fun_prop) (mx 0)]
    congr 1
    funext w i
    have hi : i.val = 0 := Nat.eq_zero_of_le_zero (mem_Iic.mp i.property)
    change w 0 = w i.val
    rw [hi]
  | succ n ih =>
    let app := fun (p : (Iic n → X) × X) (i : Iic (n+1)) =>
      if h : i.val ≤ n then p.1 ⟨i.val,mem_Iic.mpr h⟩ else p.2
    have ma : Measurable app := by
      apply measurable_pi_lambda
      intro i
      by_cases h : i.val ≤ n
      · simp only [app,dif_pos h]
        fun_prop
      · simp only [app,dif_neg h]
        exact measurable_snd
    let pair := fun w => (F n w, x (n+1) w)
    have mp : Measurable pair := (mF n).prodMk (mx (n+1))
    have happ : app ∘ pair = F (n+1) := by
      funext w i
      dsimp only [app,pair,Function.comp_apply]
      by_cases h : i.val ≤ n
      · rw [dif_pos h]
        rfl
      · have hl := mem_Iic.mp i.property
        rw [dif_neg h]
        change w (n+1) = w i.val
        rw [show i.val = n+1 by omega]
    have ht : (μ.map (F n)) ⊗ₘ κ n = μ.map pair :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => X) (μ₀ := μ₀) (κ := κ) (a := n)
    have he : μ.map pair = (ν (n+1)).map pair := by
      rw [← ht,show μ.map (F n) = (ν (n+1)).map (F n) from ih.trans (hc n)]
      exact compProd_map_condDistrib (mx (n+1)).aemeasurable
    have h := congrArg (Measure.map app) he
    rw [Measure.map_map ma mp,Measure.map_map ma mp,happ] at h
    exact h
private theorem parts_meas {d : ℕ} (n : ℕ) (i : Fin (n+1)) :
    Measurable (parts (d := d) n i) := by
  unfold parts
  split_ifs <;> fun_prop

private noncomputable def rebuild {d : ℕ} (n : ℕ) (z : Fin (n+1) → Vec d) : Trace d :=
  fun i => z (Fin.last n) - ∑ j ∈ Ico (min i n) n, -z (Fin.ofNat (n+1) j)

private theorem rebuild_meas {d : ℕ} (n : ℕ) : Measurable (rebuild (d := d) n) := by
  unfold rebuild
  fun_prop

private theorem rebuild_eq {d : ℕ} (w : Trace d) (n : ℕ) :
    rebuild n (fun i => parts n i w) = clip n w := by
  funext i
  have hs : (∑ j ∈ Ico (min i n) n, -parts n (Fin.ofNat (n+1) j) w) =
      w n - w (min i n) := by
    calc
      _ = ∑ j ∈ Ico (min i n) n, (w (j+1) - w j) := by
        refine sum_congr rfl (fun j hj => ?_)
        have h := (mem_Ico.mp hj).2
        have hj' : (Fin.ofNat (n+1) j).val = j := Nat.mod_eq_of_lt (by omega)
        simp only [parts,hj',if_neg h.ne,neg_sub]
      _ = _ := by
        rw [sum_Ico_eq_sub _ (min_le_right i n),sum_range_sub,sum_range_sub]
        abel
  simp only [rebuild,hs,clip]
  simp [parts]

private theorem law_of_parts {d : ℕ} {μ : Measure (Trace d)} {n : ℕ}
    (hi : iIndepFun (parts (d := d) n) μ) :
    μ.map (clip n) = (Measure.pi (fun i => μ.map (parts n i))).map (rebuild n) := by
  rw [← hi.map_fun_eq_pi_map (fun i => (parts_meas n i).aemeasurable),
     Measure.map_map (rebuild_meas n) (measurable_pi_lambda _ (parts_meas n))]
  congr 1
  funext w
  exact (rebuild_eq w n).symm

private theorem equal_restrictions {d : ℕ} {g h : Schedule} {μ ν : Measure (Trace d)}
    (hm : LaplacePath g μ) (hn : LaplacePath h ν) (n : ℕ) (he : ∀ i ≤ n, g.t i = h.t i) :
    μ.map (frestrictLe (π := fun _ : ℕ => Vec d) n) =
      ν.map (frestrictLe (π := fun _ : ℕ => Vec d) n) := by
  have hl (i : Fin (n+1)) : μ.map (parts n i) = ν.map (parts n i) := by
    rw [(hm.2 n).2 i,(hn.2 n).2 i]
    by_cases hi : i.val = n
    · simp only [if_pos hi, he n le_rfl]
    · simp only [if_neg hi,he i.val (by omega),he (i.val+1) (by omega)]
  have hp : μ.map (clip n) = ν.map (clip n) := by
    rw [law_of_parts (hm.2 n).1,law_of_parts (hn.2 n).1]
    simp_rw [hl]
  let F := frestrictLe (π := fun _ : ℕ => Vec d) n
  have me : Measurable F := measurable_frestrictLe n
  have mc : Measurable (clip (Y := Vec d) n) := by unfold clip;fun_prop
  have he' : F ∘ clip n = F := by
    funext w i
    change w (min i.val n) = w i.val
    rw [min_eq_left (mem_Iic.mp i.property)]
  have hc := congrArg (Measure.map F) hp
  rw [Measure.map_map me mc,Measure.map_map me mc,he'] at hc
  exact hc

private theorem parts_transfer {d : ℕ} {μ ν : Measure (Trace d)} {n : ℕ}
    (he : μ.map (frestrictLe (π := fun _ : ℕ => Vec d) n) =
      ν.map (frestrictLe (π := fun _ : ℕ => Vec d) n)) :
    μ.map (fun w i => parts n i w) = ν.map (fun w i => parts n i w) := by
  let F := frestrictLe (π := fun _ : ℕ => Vec d) n
  let pad := fun (z : Iic n → Vec d) i => z ⟨min i n,mem_Iic.mpr (min_le_right _ _)⟩
  let p := fun (w : Trace d) i => parts n i w
  have me : Measurable F := measurable_frestrictLe n
  have mp : Measurable p := measurable_pi_lambda _ (parts_meas n)
  have md : Measurable pad := by unfold pad;fun_prop
  have hp : (p ∘ pad) ∘ F = p := by
    funext w i
    dsimp only [Function.comp_apply,p,pad,F,frestrictLe_apply,parts]
    by_cases hi : i.val = n
    · simp [hi]
    · simp [hi,min_eq_left (show i.val ≤ n by omega),min_eq_left (show i.val+1 ≤ n by omega)]
  have hc := congrArg (Measure.map (p ∘ pad)) he
  rw [Measure.map_map (mp.comp md) me,Measure.map_map (mp.comp md) me,hp] at hc
  exact hc

theorem solution {d : ℕ} (g : Schedule)
    (h : ∀ n : ℕ, ∃ (u : Schedule) (ν : Measure (Trace d)),
      (∀ i ≤ n, u.t i = g.t i) ∧ LaplacePath u ν) :
    ∃ μ : Measure (Trace d), LaplacePath g μ := by
  choose u ν hu hv using h
  have hν (n : ℕ) := (hv n).1
  obtain ⟨μ,hμ,he⟩ := extension ν (fun n =>
    equal_restrictions (hv n) (hv (n+1)) n
      (fun i hi => (hu n i hi).trans (hu (n+1) i (Nat.le_succ_of_le hi)).symm))
  refine ⟨μ,hμ,?_⟩
  intro n
  have hp := parts_transfer (he n)
  have mp : Measurable (fun w : Trace d => fun i => parts n i w) :=
    measurable_pi_lambda _ (parts_meas n)
  have hl (i : Fin (n+1)) : μ.map (parts n i) = (ν n).map (parts n i) := by
    have hc := congrArg (Measure.map (fun z : Fin (n+1) → Vec d => z i)) hp
    rw [Measure.map_map (measurable_pi_apply i) mp,Measure.map_map (measurable_pi_apply i) mp] at hc
    exact hc
  constructor
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (parts_meas n i).aemeasurable)).mpr
    rw [hp,((hv n).2 n).1.map_fun_eq_pi_map (fun i => (parts_meas n i).aemeasurable)]
    simp_rw [hl]
  · intro i
    rw [hl,((hv n).2 n).2 i]
    by_cases hi : i.val = n
    · simp only [if_pos hi,hu n n le_rfl]
    · simp only [if_neg hi,hu n i.val (by omega),hu n (i.val+1) (by omega)]

-- Prove2me | solution 1 for GraphTensorCP.Supplement.theorem_B_5
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T18:44:44.025515+00:00
-- url     : https://prove2.me/submissions/42b570b6-eaa7-4bd5-a0a2-d94ed95f8895

import Mathlib
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_02.hex_38.Def_GraphTensorCP_Supplement_minCut
import Definitions.hex_1b.hex_36.Def_GraphTensorCP_Supplement_tensorAsymptoticSubrank
import Definitions.hex_95.hex_78.Def_mme_flattening
import Definitions.hex_c9.hex_ba.Def_mme_degeneration

universe u

open PiTensorProduct TensorProduct BigOperators Finset.HasAntidiagonal
open scoped Classical Matrix

namespace GTCPB5

open MME GraphTensorCP

/-! ### 1. Basic `TensorObj` Restrictions and `flatteningRank` Bounds -/

private lemma restrict_refl {K : Type u} [Field K] {d : ℕ} (X : TensorObj K d) :
    TensorObj.Restrict X X :=
  ⟨fun _ => LinearMap.id, by simp⟩

private lemma restrict_trans {K : Type u} [Field K] {d : ℕ} {X Y Z : TensorObj K d}
    (h1 : TensorObj.Restrict X Y) (h2 : TensorObj.Restrict Y Z) :
    TensorObj.Restrict X Z := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨fun i => (f i).comp (g i), ?_⟩
  rw [PiTensorProduct.map_comp, LinearMap.comp_apply, hg, hf]

private lemma restrict_kron {K : Type u} [Field K] {d : ℕ} {X₁ Y₁ X₂ Y₂ : TensorObj K d}
    (h1 : TensorObj.Restrict X₁ Y₁) (h2 : TensorObj.Restrict X₂ Y₂) :
    TensorObj.Restrict (X₁.kron X₂) (Y₁.kron Y₂) := by
  obtain ⟨f₁, hf₁⟩ := h1
  obtain ⟨f₂, hf₂⟩ := h2
  refine ⟨fun i => TensorProduct.map (f₁ i) (f₂ i), ?_⟩
  have hinter : ∀ (t₁ : PiTensorProduct K Y₁.V) (t₂ : PiTensorProduct K Y₂.V),
      PiTensorProduct.map (fun i => TensorProduct.map (f₁ i) (f₂ i)) (interchange t₁ t₂) =
        interchange (PiTensorProduct.map f₁ t₁) (PiTensorProduct.map f₂ t₂) := by
    intro t₁ t₂
    induction t₁ using PiTensorProduct.induction_on with
    | smul_tprod c₁ v₁ =>
      induction t₂ using PiTensorProduct.induction_on with
      | smul_tprod c₂ v₂ =>
        have h1' : interchange (tprod K v₁) (tprod K v₂) = tprod K fun i => v₁ i ⊗ₜ[K] v₂ i := by
          simp [interchange, interchangeOuter, interchangeInner]
        have h2' : interchange (tprod K fun i => (f₁ i) (v₁ i)) (tprod K fun i => (f₂ i) (v₂ i)) =
            tprod K fun i => (f₁ i) (v₁ i) ⊗ₜ[K] (f₂ i) (v₂ i) := by
          simp [interchange, interchangeOuter, interchangeInner]
        simp only [_root_.map_smul, LinearMap.smul_apply, h1', PiTensorProduct.map_tprod, h2',
          TensorProduct.map_tmul]
      | add x y ihx ihy => simp only [_root_.map_add, ihx, ihy]
    | add x y ihx ihy => simp only [_root_.map_add, LinearMap.add_apply, ihx, ihy]
  show PiTensorProduct.map (fun i => TensorProduct.map (f₁ i) (f₂ i)) (interchange Y₁.t Y₂.t) =
    interchange X₁.t X₂.t
  rw [hinter, hf₁, hf₂]

private lemma restrict_kronPow {K : Type u} [Field K] {d : ℕ} {X Y : TensorObj K d}
    (h : TensorObj.Restrict X Y) (N : ℕ) :
    TensorObj.Restrict (X.kronPow N) (Y.kronPow N) := by
  induction N with
  | zero => exact restrict_refl _
  | succ n ih => exact restrict_kron h ih

private lemma kron_assoc_restrict {K : Type u} [Field K] {d : ℕ} (X Y Z : TensorObj K d) :
    TensorObj.Restrict ((X.kron Y).kron Z) (X.kron (Y.kron Z)) := by
  refine ⟨fun i => (TensorProduct.assoc K (X.V i) (Y.V i) (Z.V i)).symm.toLinearMap, ?_⟩
  have haux : ∀ (t₁ : PiTensorProduct K X.V) (t₂ : PiTensorProduct K Y.V)
      (t₃ : PiTensorProduct K Z.V),
      PiTensorProduct.map (fun i => (TensorProduct.assoc K (X.V i) (Y.V i) (Z.V i)).symm.toLinearMap)
          (interchange t₁ (interchange t₂ t₃)) =
        interchange (interchange t₁ t₂) t₃ := by
    intro t₁ t₂ t₃
    induction t₁ using PiTensorProduct.induction_on with
    | smul_tprod c₁ v₁ =>
      induction t₂ using PiTensorProduct.induction_on with
      | smul_tprod c₂ v₂ =>
        induction t₃ using PiTensorProduct.induction_on with
        | smul_tprod c₃ v₃ =>
          have hI : ∀ {A B : Fin d → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
              [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)] (a : ∀ i, A i) (b : ∀ i, B i),
              interchange (tprod K a) (tprod K b) = tprod K (fun i => a i ⊗ₜ[K] b i) := fun a b => by
            simp [interchange, interchangeOuter, interchangeInner]
          simp only [_root_.map_smul, LinearMap.smul_apply, hI, PiTensorProduct.map_tprod,
            LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul]
        | add x y ihx ihy => simp only [_root_.map_add, ihx, ihy]
      | add x y ihx ihy => simp only [_root_.map_add, LinearMap.add_apply, ihx, ihy]
    | add x y ihx ihy => simp only [_root_.map_add, LinearMap.add_apply, ihx, ihy]
  exact haux X.t Y.t Z.t

private lemma one_kron_restrict {K : Type u} [Field K] {d : ℕ} (X : TensorObj K d) :
    TensorObj.Restrict X (TensorObj.oneObj.kron X) := by
  refine ⟨fun i => (TensorProduct.lid K (X.V i)).toLinearMap, ?_⟩
  have haux : ∀ t : PiTensorProduct K X.V,
      PiTensorProduct.map (fun i => (TensorProduct.lid K (X.V i)).toLinearMap)
          (interchange (tprod K (fun _ => (1 : K))) t) = t := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      have hI : interchange (tprod K (fun _ => (1 : K))) (tprod K v) =
          tprod K (fun i => (1 : K) ⊗ₜ[K] v i) := by
        simp [interchange, interchangeOuter, interchangeInner]
      simp only [_root_.map_smul, hI, PiTensorProduct.map_tprod, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul, one_smul]
    | add x y ihx ihy => simp only [_root_.map_add, ihx, ihy]
  exact haux X.t

private lemma kron_one_restrict {K : Type u} [Field K] {d : ℕ} (X : TensorObj K d) :
    TensorObj.Restrict X (X.kron TensorObj.oneObj) := by
  refine ⟨fun i => (TensorProduct.rid K (X.V i)).toLinearMap, ?_⟩
  have haux : ∀ t : PiTensorProduct K X.V,
      PiTensorProduct.map (fun i => (TensorProduct.rid K (X.V i)).toLinearMap)
          (interchange t (tprod K (fun _ => (1 : K)))) = t := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      have hI : interchange (tprod K v) (tprod K (fun _ => (1 : K))) =
          tprod K (fun i => v i ⊗ₜ[K] (1 : K)) := by
        simp [interchange, interchangeOuter, interchangeInner]
      simp only [_root_.map_smul, LinearMap.smul_apply, hI, PiTensorProduct.map_tprod,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, one_smul]
    | add x y ihx ihy => simp only [_root_.map_add, LinearMap.add_apply, ihx, ihy]
  exact haux X.t

private lemma kron_kronPow_restrict {K : Type u} [Field K] {d : ℕ} (X : TensorObj K d) (a b : ℕ) :
    TensorObj.Restrict ((X.kronPow a).kron (X.kronPow b)) (X.kronPow (a + b)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add, TensorObj.kronPow]
    refine ⟨fun i => (TensorProduct.lid K ((X.kronPow b).V i)).symm.toLinearMap, ?_⟩
    have haux : ∀ t : PiTensorProduct K (X.kronPow b).V,
        PiTensorProduct.map (fun i => (TensorProduct.lid K ((X.kronPow b).V i)).symm.toLinearMap) t =
          interchange (tprod K (fun _ => (1 : K))) t := by
      intro t
      induction t using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        have hI : interchange (tprod K (fun _ => (1 : K))) (tprod K v) =
            tprod K (fun i => (1 : K) ⊗ₜ[K] v i) := by
          simp [interchange, interchangeOuter, interchangeInner]
        simp only [_root_.map_smul, hI, PiTensorProduct.map_tprod, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_symm_apply]
      | add x y ihx ihy => simp only [_root_.map_add, ihx, ihy]
    exact haux (X.kronPow b).t
  | succ a ih =>
    rw [Nat.succ_add, TensorObj.kronPow, TensorObj.kronPow]
    exact restrict_trans (kron_assoc_restrict X (X.kronPow a) (X.kronPow b))
      (restrict_kron (restrict_refl X) ih)

private lemma kronPow_mul_restrict {K : Type u} [Field K] {d : ℕ} (X : TensorObj K d) (a b : ℕ) :
    TensorObj.Restrict ((X.kronPow a).kronPow b) (X.kronPow (a * b)) := by
  induction b with
  | zero => rw [Nat.mul_zero, TensorObj.kronPow, TensorObj.kronPow]; exact restrict_refl _
  | succ b ih =>
    rw [Nat.mul_succ, add_comm (a * b) a, TensorObj.kronPow]
    exact restrict_trans (restrict_kron (restrict_refl _) ih) (kron_kronPow_restrict X a (a * b))

private lemma diagObj_mul_restrict_kron {K : Type u} [Field K] {d : ℕ} (a b : ℕ) :
    TensorObj.Restrict (TensorObj.diagObj K d (a * b))
      ((TensorObj.diagObj K d a).kron (TensorObj.diagObj K d b)) := by
  let f : ∀ _ : Fin d, ((Fin a → K) ⊗[K] (Fin b → K)) →ₗ[K] (Fin (a * b) → K) := fun _ =>
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v k => u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2
            map_add' := fun x y => by funext k; dsimp; ring
            map_smul' := fun r x => by funext k; dsimp; ring }
        map_add' := fun x y => by apply LinearMap.ext; intro v; funext k; dsimp; ring
        map_smul' := fun r x => by apply LinearMap.ext; intro v; funext k; dsimp; ring }
  refine ⟨f, ?_⟩
  change PiTensorProduct.map f
      (interchange (∑ i : Fin a, tprod K (fun _ : Fin d => (Pi.single i (1 : K) : Fin a → K)))
        (∑ j : Fin b, tprod K (fun _ : Fin d => (Pi.single j (1 : K) : Fin b → K)))) =
    (TensorObj.diagObj K d (a * b)).t
  have hinter :
      interchange (∑ i : Fin a, tprod K (fun _ : Fin d => (Pi.single i (1 : K) : Fin a → K)))
        (∑ j : Fin b, tprod K (fun _ : Fin d => (Pi.single j (1 : K) : Fin b → K))) =
      ∑ p : Fin a × Fin b, tprod K (fun _ : Fin d => (Pi.single p.1 (1 : K) : Fin a → K) ⊗ₜ[K]
        (Pi.single p.2 (1 : K) : Fin b → K)) := by
    conv_lhs => arg 1; rw [_root_.map_sum]
    rw [LinearMap.sum_apply]
    simp_rw [_root_.map_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [interchange, interchangeOuter, interchangeInner]
  erw [hinter, _root_.map_sum]
  change ∑ x : Fin a × Fin b,
      PiTensorProduct.map f (tprod K (fun _ : Fin d => (Pi.single x.1 (1 : K) : Fin a → K) ⊗ₜ[K]
        (Pi.single x.2 (1 : K) : Fin b → K))) =
    ∑ k : Fin (a * b), tprod K (fun _ : Fin d => (Pi.single k (1 : K) : Fin (a * b) → K))
  rw [← finProdFinEquiv.sum_comp (fun k => tprod K (fun _ : Fin d => (Pi.single k (1 : K) : Fin (a * b) → K)))]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  erw [PiTensorProduct.map_tprod]
  congr 1; funext _; funext k
  change (Pi.single i (1 : K) : Fin a → K) (finProdFinEquiv.symm k).1 *
      (Pi.single j (1 : K) : Fin b → K) (finProdFinEquiv.symm k).2 =
    (Pi.single (finProdFinEquiv (i, j)) (1 : K) : Fin (a * b) → K) k
  by_cases hk : k = finProdFinEquiv (i, j)
  · subst hk; simp
  · have hne : finProdFinEquiv.symm k ≠ (i, j) := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
    rw [Pi.single_eq_of_ne hk]
    rcases ne_or_eq (finProdFinEquiv.symm k).1 i with h1 | h1
    · rw [Pi.single_eq_of_ne h1, zero_mul]
    · have h2 : (finProdFinEquiv.symm k).2 ≠ j := fun h2 => hne (Prod.ext h1 h2)
      rw [Pi.single_eq_of_ne h2, mul_zero]

private lemma diagObj_pow_restrict_kronPow {K : Type u} [Field K] {d : ℕ} (R N : ℕ) :
    TensorObj.Restrict (TensorObj.diagObj K d (R ^ N)) ((TensorObj.diagObj K d R).kronPow N) := by
  induction N with
  | zero =>
    rw [pow_zero, TensorObj.kronPow]
    let g : ∀ _ : Fin d, K →ₗ[K] (Fin 1 → K) := fun _ =>
      { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine ⟨g, ?_⟩
    change PiTensorProduct.map g (tprod K fun _ => (1 : K)) =
      ∑ j : Fin 1, tprod K (fun _ => (Pi.single j (1 : K) : Fin 1 → K))
    rw [PiTensorProduct.map_tprod, Fin.sum_univ_one]
    congr 1; funext _; funext i; simp [g, Fin.fin_one_eq_zero i]
  | succ n ih =>
    rw [pow_succ', TensorObj.kronPow]
    exact restrict_trans (diagObj_mul_restrict_kron R (R ^ n)) (restrict_kron (restrict_refl _) ih)

private lemma tensorSubrankObj_le_flatteningRank {K : Type u} [Field K] {d : ℕ}
    (hd : 2 ≤ d) (σ : Split (Fin d)) (T : TensorObj K d) :
    Supplement.tensorSubrankObj hd T ≤ flatteningRank σ T := by
  have hne : {r : ℕ | TensorObj.Restrict (TensorObj.diagObj K d r) T}.Nonempty := by
    refine ⟨0, ⟨fun _ => 0, ?_⟩⟩
    have h0 : (TensorObj.diagObj K d 0).t = 0 := by
      change (∑ j : Fin 0, tprod K (fun _ : Fin d => (Pi.single j (1 : K) : Fin 0 → K))) = 0; simp
    rw [h0]
    have hne_i : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    induction T.t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [_root_.map_smul, PiTensorProduct.map_tprod,
        (PiTensorProduct.tprod K).map_coord_zero ⟨0, by omega⟩ rfl, smul_zero]
    | add x y ihx ihy => rw [_root_.map_add, ihx, ihy, add_zero]
  have hbdd : BddAbove {r : ℕ | TensorObj.Restrict (TensorObj.diagObj K d r) T} := by
    refine ⟨flatteningRank σ T, fun r hr => ?_⟩
    have h1 := flatteningRank_mono σ hr
    rwa [flatteningRank_diag] at h1
  exact csSup_le hne fun r hr => by
    have h1 := flatteningRank_mono σ hr
    rwa [flatteningRank_diag] at h1

private lemma le_tensorSubrankObj_iff {K : Type u} [Field K] {d : ℕ}
    (hd : 2 ≤ d) {T : TensorObj K d} {r : ℕ} :
    r ≤ Supplement.tensorSubrankObj hd T ↔ TensorObj.Restrict (TensorObj.diagObj K d r) T := by
  have hbdd : BddAbove {m : ℕ | TensorObj.Restrict (TensorObj.diagObj K d m) T} := by
    refine ⟨flatteningRank (diagSplit (by omega : 1 < d)) T, fun m hm => ?_⟩
    have h1 := flatteningRank_mono (diagSplit (by omega : 1 < d)) hm
    rwa [flatteningRank_diag] at h1
  constructor
  · intro hle
    have hmem : Supplement.tensorSubrankObj hd T ∈
        {m : ℕ | TensorObj.Restrict (TensorObj.diagObj K d m) T} := by
      apply Nat.sSup_mem
      · refine ⟨0, ⟨fun _ => 0, ?_⟩⟩
        have h0 : (TensorObj.diagObj K d 0).t = 0 := by
          change (∑ j : Fin 0, tprod K (fun _ : Fin d => (Pi.single j (1 : K) : Fin 0 → K))) = 0; simp
        rw [h0]
        induction T.t using PiTensorProduct.induction_on with
        | smul_tprod c v =>
          rw [_root_.map_smul, PiTensorProduct.map_tprod,
            (PiTensorProduct.tprod K).map_coord_zero ⟨0, by omega⟩ rfl, smul_zero]
        | add x y ihx ihy => rw [_root_.map_add, ihx, ihy, add_zero]
      · exact hbdd
    exact restrict_trans (diag_le_restrict (by omega) hle) hmem
  · intro hr
    exact le_csSup hbdd hr

private lemma tensorSubrankObj_mono {K : Type u} [Field K] {d : ℕ}
    (hd : 2 ≤ d) {X Y : TensorObj K d} (hXY : TensorObj.Restrict X Y) :
    Supplement.tensorSubrankObj hd X ≤ Supplement.tensorSubrankObj hd Y := by
  rw [le_tensorSubrankObj_iff hd]
  exact restrict_trans ((le_tensorSubrankObj_iff hd).mp le_rfl) hXY

private lemma flatteningRank_le_finrank_S {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X : TensorObj K d) :
    flatteningRank σ X ≤ ∏ i : σ.S, Module.finrank K (X.V i.1) := by
  unfold flatteningRank
  have hfinS : FiniteDimensional K (PiTensorProduct K (fun i : σ.S => X.V i.1)) :=
    Module.Finite.of_basis (Basis.piTensorProduct (fun i => Module.Free.chooseBasis K (X.V i.1)))
  have hfinSc : FiniteDimensional K (PiTensorProduct K (fun i : Sc σ => X.V i.1)) :=
    Module.Finite.of_basis (Basis.piTensorProduct (fun i => Module.Free.chooseBasis K (X.V i.1)))
  have hle : Module.finrank K (LinearMap.range (flatteningMap σ X)) ≤
      Module.finrank K (Module.Dual K (PiTensorProduct K (fun i : σ.S => X.V i.1))) :=
    LinearMap.finrank_range_le (flatteningMap σ X)
  rw [Subspace.dual_finrank_eq] at hle
  have hcard : Module.finrank K (PiTensorProduct K (fun i : σ.S => X.V i.1)) =
      ∏ i : σ.S, Module.finrank K (X.V i.1) := by
    let b := fun i : σ.S => Module.Free.chooseBasis K (X.V i.1)
    let B := Basis.piTensorProduct b
    rw [Module.finrank_eq_card_basis B, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Module.finrank_eq_card_basis (b i)]
  exact hle.trans_eq hcard

private lemma tensorAsymptoticRank_bddAbove {K : Type u} [Field K] {d : ℕ}
    (hd : 2 ≤ d) (T : TensorObj K d) :
    BddAbove (Set.range fun N : ℕ =>
      (Supplement.tensorSubrankObj hd (T.kronPow (N + 1)) : ℝ) ^ ((1 : ℝ) / (N + 1))) := by
  have : NeZero d := ⟨by omega⟩
  let v0 : Fin d := 0
  let C : ℕ := max 1 (Module.finrank K (T.V v0))
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_left _ _
  refine ⟨(C : ℝ), ?_⟩
  rintro _ ⟨N, rfl⟩
  let σ := diagSplit (by omega : 1 < d)
  have hfr_le : flatteningRank σ (T.kronPow (N + 1)) ≤ C ^ (N + 1) := by
    have h1 := flatteningRank_le_finrank_S σ (T.kronPow (N + 1))
    have hprod_eq : ∏ i : σ.S, Module.finrank K ((T.kronPow (N + 1)).V i.1) =
        Module.finrank K ((T.kronPow (N + 1)).V v0) := by
      refine Finset.prod_eq_single (⟨v0, by simp [σ, diagSplit, v0]⟩ : σ.S) (fun i _ hi => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      exfalso; apply hi; apply Subtype.ext; exact Fin.ext (by simpa [σ, diagSplit, v0] using i.2)
    have hdim_pow : ∀ M : ℕ, Module.finrank K ((T.kronPow M).V v0) =
        (Module.finrank K (T.V v0)) ^ M := fun M => by
      induction M with
      | zero => change Module.finrank K K = 1; exact Module.finrank_self K
      | succ m ih =>
        rw [TensorObj.kronPow, TensorObj.kron, Module.finrank_tensorProduct, ih, pow_succ']
    rw [hprod_eq, hdim_pow] at h1
    exact h1.trans (Nat.pow_le_pow_left (le_max_right _ _) _)
  have hsub_le : (Supplement.tensorSubrankObj hd (T.kronPow (N + 1)) : ℝ) ≤
      ((C : ℝ) ^ (N + 1)) := by
    have hnat := (tensorSubrankObj_le_flatteningRank hd σ (T.kronPow (N + 1))).trans hfr_le
    exact_mod_cast hnat
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc (Supplement.tensorSubrankObj hd (T.kronPow (N + 1)) : ℝ) ^ ((1 : ℝ) / (N + 1))
      ≤ ((C : ℝ) ^ (N + 1)) ^ ((1 : ℝ) / (N + 1)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hsub_le (by positivity)
    _ = (C : ℝ) := by
        rw [← Real.rpow_natCast (C : ℝ) (N + 1), ← Real.rpow_mul (by linarith)]
        push_cast; rw [mul_one_div_cancel hN1.ne', Real.rpow_one]

private lemma rpow_tensorSubrankObj_le_asymptoticSubrank {K : Type u} [Field K] {d : ℕ}
    (hd : 2 ≤ d) (T : TensorObj K d) {N : ℕ} (hN : 1 ≤ N) :
    (Supplement.tensorSubrankObj hd (T.kronPow N) : ℝ) ^ ((1 : ℝ) / N) ≤
      Supplement.tensorAsymptoticSubrank hd T := by
  have hN_eq : N = (N - 1) + 1 := by omega
  conv_lhs => rw [hN_eq]
  have hcast : ((1 : ℝ) / ((N - 1 : ℕ) + 1 : ℕ)) = (1 : ℝ) / ((N - 1 : ℕ) + 1) := by
    push_cast; rfl
  rw [hcast]
  exact le_ciSup (tensorAsymptoticRank_bddAbove hd T) (N - 1)

private noncomputable def interchangeLinearEquiv {K : Type u} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (V W : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)] :
    (PiTensorProduct K V ⊗[K] PiTensorProduct K W) ≃ₗ[K]
      PiTensorProduct K (fun i => V i ⊗[K] W i) := by
  let bV := fun i => Module.Free.chooseBasis K (V i)
  let bW := fun i => Module.Free.chooseBasis K (W i)
  let bL := (Basis.piTensorProduct bV).tensorProduct (Basis.piTensorProduct bW)
  let bR := Basis.piTensorProduct (fun i => (bV i).tensorProduct (bW i))
  let eIdx : ((i : ι) → Module.Free.ChooseBasisIndex K (V i)) ×
      ((i : ι) → Module.Free.ChooseBasisIndex K (W i)) ≃
      ((i : ι) → Module.Free.ChooseBasisIndex K (V i) × Module.Free.ChooseBasisIndex K (W i)) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  refine LinearEquiv.ofLinearMap
    (TensorProduct.lift (interchange : PiTensorProduct K V →ₗ[K] PiTensorProduct K W →ₗ[K] _))
    (bR.constr K fun f => bL (eIdx.symm f)) ?_ ?_
  · apply bR.ext
    intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis]
    have hbL : bL (eIdx.symm f) =
        (Basis.piTensorProduct bV (fun i => (f i).1)) ⊗ₜ[K]
          (Basis.piTensorProduct bW (fun i => (f i).2)) := by
      dsimp only [bL]; rw [Module.Basis.tensorProduct_apply]; rfl
    rw [hbL, TensorProduct.lift.tmul]
    have h1 : Basis.piTensorProduct bV (fun i => (f i).1) = tprod K fun i => bV i (f i).1 := by
      rw [Basis.piTensorProduct_apply]
    have h2 : Basis.piTensorProduct bW (fun i => (f i).2) = tprod K fun i => bW i (f i).2 := by
      rw [Basis.piTensorProduct_apply]
    rw [h1, h2]
    have hinc : interchange (tprod K fun i => bV i (f i).1) (tprod K fun i => bW i (f i).2) =
        tprod K fun i => bV i (f i).1 ⊗ₜ[K] bW i (f i).2 := by
      simp [interchange, interchangeOuter, interchangeInner]
    rw [hinc]
    dsimp only [bR]
    rw [Basis.piTensorProduct_apply]
    congr 1; funext i; exact (Module.Basis.tensorProduct_apply (bV i) (bW i) (f i).1 (f i).2).symm
  · apply bL.ext
    intro ⟨f₁, f₂⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hbL : bL (f₁, f₂) =
        (Basis.piTensorProduct bV f₁) ⊗ₜ[K] (Basis.piTensorProduct bW f₂) := by
      dsimp only [bL]; rw [Module.Basis.tensorProduct_apply]
    have h1 : Basis.piTensorProduct bV f₁ = tprod K fun i => bV i (f₁ i) := by
      rw [Basis.piTensorProduct_apply]
    have h2 : Basis.piTensorProduct bW f₂ = tprod K fun i => bW i (f₂ i) := by
      rw [Basis.piTensorProduct_apply]
    have hinc : interchange (tprod K fun i => bV i (f₁ i)) (tprod K fun i => bW i (f₂ i)) =
        bR (eIdx (f₁, f₂)) := by
      dsimp only [bR]
      rw [Basis.piTensorProduct_apply]
      simp [interchange, interchangeOuter, interchangeInner, eIdx, Module.Basis.tensorProduct_apply]
    conv_lhs =>
      rw [hbL, TensorProduct.lift.tmul, h1, h2, hinc, Module.Basis.constr_basis,
        Equiv.symm_apply_apply]

private lemma finrank_range_tensorProduct_map {K : Type u} [Field K]
    {U₁ V₁ U₂ V₂ : Type u}
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup U₂] [Module K U₂] [AddCommGroup V₂] [Module K V₂]
    [Module.Finite K V₁] [Module.Finite K V₂]
    (T₁ : U₁ →ₗ[K] V₁) (T₂ : U₂ →ₗ[K] V₂) :
    Module.finrank K (LinearMap.range (TensorProduct.map T₁ T₂)) =
      Module.finrank K (LinearMap.range T₁) * Module.finrank K (LinearMap.range T₂) := by
  have hdecomp : TensorProduct.map T₁ T₂ =
      (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype).comp
        (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict) := by
    rw [← TensorProduct.map_comp]
    congr 1
  rw [hdecomp]
  have hsurj : Function.Surjective (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict) :=
    TensorProduct.map_surjective T₁.surjective_rangeRestrict T₂.surjective_rangeRestrict
  have hrange : LinearMap.range
      ((TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype).comp
        (TensorProduct.map T₁.rangeRestrict T₂.rangeRestrict)) =
      LinearMap.range (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)
  rw [hrange]
  obtain ⟨r₁, hr₁⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range T₁).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  obtain ⟨r₂, hr₂⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range T₂).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  have hinj : Function.Injective (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype) := by
    refine Function.HasLeftInverse.injective ⟨TensorProduct.map r₁ r₂, fun x => ?_⟩
    change ((TensorProduct.map r₁ r₂).comp
      (TensorProduct.map (LinearMap.range T₁).subtype (LinearMap.range T₂).subtype)) x = x
    rw [← TensorProduct.map_comp, hr₁, hr₂, TensorProduct.map_id, LinearMap.id_apply]
  have heq_range := LinearEquiv.ofInjective _ hinj
  rw [← heq_range.finrank_eq]
  exact Module.finrank_tensorProduct

private lemma flatteningRank_kron {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X Y : TensorObj K d) :
    flatteningRank σ (TensorObj.kron X Y) = flatteningRank σ X * flatteningRank σ Y := by
  let A₁ := PiTensorProduct K (fun i : σ.S => X.V i)
  let A₂ := PiTensorProduct K (fun i : σ.S => Y.V i)
  let B₁ := PiTensorProduct K (fun i : Sc σ => X.V i)
  let B₂ := PiTensorProduct K (fun i : Sc σ => Y.V i)
  have : Module.Finite K A₁ := Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (X.V i))
  have : Module.Finite K A₂ := Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (Y.V i))
  have : Module.Finite K B₁ := Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (X.V i))
  have : Module.Finite K B₂ := Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis K (Y.V i))
  let eS := interchangeLinearEquiv (K := K) (fun i : σ.S => X.V i) (fun i : σ.S => Y.V i)
  let eSc := interchangeLinearEquiv (K := K) (fun i : Sc σ => X.V i) (fun i : Sc σ => Y.V i)
  let eDual : (Module.Dual K A₁ ⊗[K] Module.Dual K A₂) ≃ₗ[K]
      Module.Dual K (PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i)) :=
    (TensorProduct.dualDistribEquiv K A₁ A₂).trans eS.symm.dualMap
  have hsplit : ∀ (t₁ : PiTensorProduct K X.V) (t₂ : PiTensorProduct K Y.V),
      splitTensorEquiv σ (interchange t₁ t₂) =
        TensorProduct.map eS.toLinearMap eSc.toLinearMap
          (TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂
            ((splitTensorEquiv σ t₁) ⊗ₜ[K] (splitTensorEquiv σ t₂))) := by
    intro t₁ t₂
    induction t₁ using PiTensorProduct.induction_on with
    | smul_tprod c₁ v₁ =>
      induction t₂ using PiTensorProduct.induction_on with
      | smul_tprod c₂ v₂ =>
        have hinc : interchange (c₁ • tprod K v₁) (c₂ • tprod K v₂) =
            c₁ • c₂ • tprod K (fun i => v₁ i ⊗ₜ[K] v₂ i) := by
          simp [interchange, interchangeOuter, interchangeInner, smul_comm c₂ c₁]
        rw [hinc, map_smul, map_smul, splitTensorEquiv_tprod]
        rw [map_smul, map_smul, splitTensorEquiv_tprod, splitTensorEquiv_tprod]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, smul_smul]
        rw [mul_comm c₁ c₂]
        congr 1
        have hcomm_t : TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂
            ((tprod K (fun i : σ.S => v₁ i) ⊗ₜ[K] tprod K (fun i : Sc σ => v₁ i)) ⊗ₜ[K]
             (tprod K (fun i : σ.S => v₂ i) ⊗ₜ[K] tprod K (fun i : Sc σ => v₂ i))) =
            (tprod K (fun i : σ.S => v₁ i) ⊗ₜ[K] tprod K (fun i : σ.S => v₂ i)) ⊗ₜ[K]
            (tprod K (fun i : Sc σ => v₁ i) ⊗ₜ[K] tprod K (fun i : Sc σ => v₂ i)) :=
          TensorProduct.tensorTensorTensorComm_tmul _ _ _ _ _
        rw [hcomm_t, TensorProduct.map_tmul]
        congr 1
        · change _ = eS (tprod K (fun i : σ.S => v₁ i) ⊗ₜ[K] tprod K (fun i : σ.S => v₂ i))
          simp [eS, interchangeLinearEquiv, interchange, interchangeOuter, interchangeInner]
        · change _ = eSc (tprod K (fun i : Sc σ => v₁ i) ⊗ₜ[K] tprod K (fun i : Sc σ => v₂ i))
          simp [eSc, interchangeLinearEquiv, interchange, interchangeOuter, interchangeInner]
      | add y₁ y₂ ihy₁ ihy₂ =>
        simp only [map_add, TensorProduct.tmul_add, ihy₁, ihy₂]
    | add x₁ x₂ ihx₁ ihx₂ =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ihx₁, ihx₂]
  have hcomm : ∀ (z₁ : A₁ ⊗[K] B₁) (z₂ : A₂ ⊗[K] B₂),
      (tensorToDualHom K _ _
        (TensorProduct.map eS.toLinearMap eSc.toLinearMap
          (TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂ (z₁ ⊗ₜ[K] z₂)))).comp
          eDual.toLinearMap =
      eSc.toLinearMap.comp (TensorProduct.map (tensorToDualHom K A₁ B₁ z₁) (tensorToDualHom K A₂ B₂ z₂)) := by
    intro z₁ z₂
    induction z₁ using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_comp, ih₁, ih₂,
        TensorProduct.map_add_left, LinearMap.comp_add]
    | tmul a₁ b₁ =>
      induction z₂ using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_comp, ih₁, ih₂,
          TensorProduct.map_add_right, LinearMap.comp_add]
      | tmul a₂ b₂ =>
        apply TensorProduct.ext'
        intro f₁ f₂
        have hcomm_t : TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂
            ((a₁ ⊗ₜ[K] b₁) ⊗ₜ[K] (a₂ ⊗ₜ[K] b₂)) = (a₁ ⊗ₜ[K] a₂) ⊗ₜ[K] (b₁ ⊗ₜ[K] b₂) :=
          TensorProduct.tensorTensorTensorComm_tmul _ _ _ _ _
        simp only [hcomm_t, TensorProduct.map_tmul, LinearMap.comp_apply, tensorToDualHom_tmul]
        have heval : eDual (f₁ ⊗ₜ[K] f₂) (eS (a₁ ⊗ₜ[K] a₂)) = f₁ a₁ * f₂ a₂ := by
          simp [eDual, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
            TensorProduct.dualDistribEquiv]
        change (eDual (f₁ ⊗ₜ[K] f₂)) (eS (a₁ ⊗ₜ[K] a₂)) • eSc (b₁ ⊗ₜ[K] b₂) =
          eSc ((f₁ a₁ • b₁) ⊗ₜ[K] (f₂ a₂ • b₂))
        rw [heval]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, smul_smul,
          mul_comm (f₁ a₁) (f₂ a₂)]
  have hmap : flatteningMap σ (TensorObj.kron X Y) =
      (eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap := by
    unfold flatteningMap
    have h1 := hcomm (splitTensorEquiv σ X.t) (splitTensorEquiv σ Y.t)
    have hsp := hsplit X.t Y.t
    change (tensorToDualHom K _ _ (splitTensorEquiv σ (interchange X.t Y.t))) = _
    rw [hsp, ← h1]
    ext g
    simp
  unfold flatteningRank
  change Module.finrank K ↥(LinearMap.range (flatteningMap σ (TensorObj.kron X Y))) = _
  rw [hmap]
  have hrange : LinearMap.range
      ((eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap) =
      Submodule.map eSc.toLinearMap
        (LinearMap.range (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eDual.symm.surjective)]
    rw [LinearMap.range_comp]
  change Module.finrank K ↥(LinearMap.range
      ((eSc.toLinearMap.comp (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y))).comp
        eDual.symm.toLinearMap)) = _
  rw [hrange]
  have hinj_eSc : Function.Injective eSc.toLinearMap := eSc.injective
  rw [← (Submodule.equivMapOfInjective eSc.toLinearMap hinj_eSc
    (LinearMap.range (TensorProduct.map (flatteningMap σ X) (flatteningMap σ Y)))).finrank_eq]
  exact finrank_range_tensorProduct_map (flatteningMap σ X) (flatteningMap σ Y)

private lemma flatteningRank_oneObj {K : Type u} [Field K] {d : ℕ} (σ : Split (Fin d)) :
    flatteningRank σ (TensorObj.oneObj (K := K) (d := d)) = 1 := by
  have heq : (TensorObj.diagObj K d 1).Restrict TensorObj.oneObj ∧
      TensorObj.oneObj.Restrict (TensorObj.diagObj K d 1) := by
    constructor
    · let g₁ : ∀ _ : Fin d, K →ₗ[K] (Fin 1 → K) := fun _ =>
        { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      refine ⟨g₁, ?_⟩
      have ht : PiTensorProduct.map g₁ (tprod K fun _ => (1 : K)) =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) := by
        rw [PiTensorProduct.map_tprod]
        congr 1; funext _; funext i; simp [g₁, Fin.fin_one_eq_zero i]
      have hdt : (TensorObj.diagObj K d 1).t =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) :=
        Fin.sum_univ_one (fun j => tprod K fun _ => (Pi.single j (1 : K) : Fin 1 → K))
      rw [hdt]; exact ht
    · let g₂ : ∀ _ : Fin d, (Fin 1 → K) →ₗ[K] K := fun _ =>
        { toFun := fun v => v 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      refine ⟨g₂, ?_⟩
      have ht : PiTensorProduct.map g₂ (tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K)) =
          tprod K fun _ => (1 : K) := by
        rw [PiTensorProduct.map_tprod]; rfl
      have hdt : (TensorObj.diagObj K d 1).t =
          tprod K fun _ => (Pi.single 0 (1 : K) : Fin 1 → K) :=
        Fin.sum_univ_one (fun j => tprod K fun _ => (Pi.single j (1 : K) : Fin 1 → K))
      rw [hdt]; exact ht
  have h1 := (flatteningRank_diag (K := K) σ 1).symm.trans_le (flatteningRank_mono σ heq.1)
  have h2 := (flatteningRank_mono σ heq.2).trans_eq (flatteningRank_diag (K := K) σ 1)
  omega

private lemma flatteningRank_kronPow {K : Type u} [Field K] {d : ℕ}
    (σ : Split (Fin d)) (X : TensorObj K d) (M : ℕ) :
    flatteningRank σ (X.kronPow M) = (flatteningRank σ X) ^ M := by
  induction M with
  | zero => rw [TensorObj.kronPow, pow_zero, flatteningRank_oneObj]
  | succ m ih => rw [TensorObj.kronPow, flatteningRank_kron, ih, pow_succ']

open scoped Classical in
private lemma flatteningRank_wt_le {K : Type u} [Field K] {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) (σ : Split (Fin n)) :
    (flatteningRank σ (wt K Q) : ℝ) ≤ (2 : ℝ) ^ cutWeight (logWeight Q) σ.S := by
  set X := wt K Q
  have hQ_pos : ∀ a b : Fin n, 0 < Q a b := fun a b => hQ.2.1 a b
  let bV : ∀ v : Fin n, Module.Basis ((j : Fin n) → Fin (Q v j)) K (X.V v) :=
    fun v => Pi.basisFun K ((j : Fin n) → Fin (Q v j))
  let bS : Module.Basis (∀ i : σ.S, (j : Fin n) → Fin (Q i.1 j)) K
      (PiTensorProduct K (fun i : σ.S => X.V i)) :=
    Basis.piTensorProduct (fun i : σ.S => bV i.1)
  let bSc : Module.Basis (∀ i : Sc σ, (j : Fin n) → Fin (Q i.1 j)) K
      (PiTensorProduct K (fun i : Sc σ => X.V i)) :=
    Basis.piTensorProduct (fun i : Sc σ => bV i.1)
  let Symm := Finset.univ.filter
    (fun lab : (i : Fin n) → (j : Fin n) → Fin (Q i j) => IsSymmLabel lab)
  let Cross := ∀ (i : σ.S) (j : Sc σ), Fin (Q i.1 j.1)
  let projCross (lab : (i : Fin n) → (j : Fin n) → Fin (Q i j)) : Cross :=
    fun i j => lab i.1 j.1
  let vSc (c : Cross) : PiTensorProduct K (fun i : Sc σ => X.V i) :=
    ∑ lab ∈ Finset.univ.filter (fun labSc : (∀ i : Sc σ, (j : Fin n) → Fin (Q i.1 j)) =>
        (∀ i j : Sc σ, (labSc i j.1 : ℕ) = labSc j i.1) ∧
        (∀ (j : Sc σ) (i : σ.S), (labSc j i.1 : ℕ) = (c i j : ℕ))),
      bSc lab
  have hsplit_X : splitTensorEquiv σ X.t =
      ∑ lab ∈ Symm, (bS (fun i : σ.S => lab i.1)) ⊗ₜ[K] (bSc (fun i : Sc σ => lab i.1)) := by
    have hXt : X.t = ∑ lab ∈ Symm, tprod K (fun v => (Pi.single (lab v) (1 : K) : X.V v)) := rfl
    erw [hXt, _root_.map_sum]
    refine Finset.sum_congr rfl fun lab _ => ?_
    erw [splitTensorEquiv_tprod]
    congr 1
    · dsimp [bS]; erw [Basis.piTensorProduct_apply]
      congr 1; funext s; exact (Pi.basisFun_apply K _ (lab s.1)).symm
    · dsimp [bSc]; erw [Basis.piTensorProduct_apply]
      congr 1; funext s; exact (Pi.basisFun_apply K _ (lab s.1)).symm
  let SymmS (c : Cross) := Finset.univ.filter
    (fun labS : (∀ i : σ.S, (j : Fin n) → Fin (Q i.1 j)) =>
      (∀ i j : σ.S, (labS i j.1 : ℕ) = labS j i.1) ∧
      (∀ (i : σ.S) (j : Sc σ), labS i j.1 = c i j))
  let SymmSc (c : Cross) := Finset.univ.filter
    (fun labSc : (∀ i : Sc σ, (j : Fin n) → Fin (Q i.1 j)) =>
      (∀ i j : Sc σ, (labSc i j.1 : ℕ) = labSc j i.1) ∧
      (∀ (j : Sc σ) (i : σ.S), (labSc j i.1 : ℕ) = (c i j : ℕ)))
  have hrange_sub : LinearMap.range (flatteningMap σ X) ≤
      Submodule.span K (Set.range vSc) := by
    rintro _ ⟨f, rfl⟩
    unfold flatteningMap
    rw [hsplit_X, _root_.map_sum, LinearMap.sum_apply]
    simp_rw [tensorToDualHom_tmul]
    have hfib : (∑ lab ∈ Symm, f (bS (fun i : σ.S => lab i.1)) • bSc (fun i : Sc σ => lab i.1)) =
        ∑ c : Cross, (∑ labS ∈ SymmS c, f (bS labS)) • vSc c := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := projCross) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [vSc]
      simp_rw [Finset.sum_smul, Finset.smul_sum]
      rw [← Finset.sum_product']
      let mkLab : (∀ i : σ.S, (j : Fin n) → Fin (Q i.1 j)) →
          (∀ i : Sc σ, (j : Fin n) → Fin (Q i.1 j)) →
          (i : Fin n) → (j : Fin n) → Fin (Q i j) := fun labS labSc i =>
        if hi : i ∈ σ.S then labS ⟨i, hi⟩ else labSc ⟨i, Finset.mem_compl.mpr hi⟩
      refine (Finset.sum_bij (fun p _ => mkLab p.1 p.2) ?_ ?_ ?_ ?_).symm
      · rintro ⟨labS, labSc⟩ hp
        obtain ⟨hpS, hpSc⟩ := Finset.mem_product.mp hp
        have hS := (Finset.mem_filter.mp hpS).2
        have hSc := (Finset.mem_filter.mp hpSc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩, ?_⟩
        · dsimp [mkLab]
          by_cases hi : i ∈ σ.S <;> by_cases hj : j ∈ σ.S
          · rw [dif_pos hi, dif_pos hj]
            exact hS.1 ⟨i, hi⟩ ⟨j, hj⟩
          · rw [dif_pos hi, dif_neg hj]
            exact (congrArg Fin.val (hS.2 ⟨i, hi⟩ ⟨j, Finset.mem_compl.mpr hj⟩)).trans
              (hSc.2 ⟨j, Finset.mem_compl.mpr hj⟩ ⟨i, hi⟩).symm
          · rw [dif_neg hi, dif_pos hj]
            exact (hSc.2 ⟨i, Finset.mem_compl.mpr hi⟩ ⟨j, hj⟩).trans
              (congrArg Fin.val (hS.2 ⟨j, hj⟩ ⟨i, Finset.mem_compl.mpr hi⟩)).symm
          · rw [dif_neg hi, dif_neg hj]
            exact hSc.1 ⟨i, Finset.mem_compl.mpr hi⟩ ⟨j, Finset.mem_compl.mpr hj⟩
        · funext i j; dsimp [projCross, mkLab]; rw [dif_pos i.2]; exact hS.2 i j
      · rintro ⟨labS₁, labSc₁⟩ _ ⟨labS₂, labSc₂⟩ _ heq
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · have h1 := congrFun heq i.1
          dsimp [mkLab] at h1; rwa [dif_pos i.2, dif_pos i.2] at h1
        · have h1 := congrFun heq j.1
          have hj : j.1 ∉ σ.S := Finset.mem_compl.mp j.2
          dsimp [mkLab] at h1; rwa [dif_neg hj, dif_neg hj] at h1
      · intro lab hlab
        obtain ⟨hlab_s, hproj⟩ := Finset.mem_filter.mp hlab
        have hsymm := (Finset.mem_filter.mp hlab_s).2
        refine ⟨(fun i => lab i.1, fun j => lab j.1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => hsymm i.1 j.1, fun i j => ?_⟩
          exact congrFun (congrFun hproj i) j
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => hsymm i.1 j.1, fun j i => ?_⟩
          have h1 := congrArg Fin.val (congrFun (congrFun hproj i) j)
          exact (hsymm j.1 i.1).trans h1
        · funext i; dsimp [mkLab]; split_ifs <;> rfl
      · rintro ⟨labS, labSc⟩ _
        have h1 : (fun i : σ.S => mkLab labS labSc i.1) = labS := by
          funext i; dsimp [mkLab]; rw [dif_pos i.2]
        have h2 : (fun j : Sc σ => mkLab labS labSc j.1) = labSc := by
          funext j; dsimp [mkLab]; rw [dif_neg (Finset.mem_compl.mp j.2)]
        rw [h1, h2]
    rw [hfib]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  have hfinSc : FiniteDimensional K (PiTensorProduct K (fun i : Sc σ => X.V i)) :=
    Module.Finite.of_basis bSc
  have hfr_le : flatteningRank σ X ≤ Fintype.card Cross := by
    unfold flatteningRank
    refine (Submodule.finrank_mono hrange_sub).trans ?_
    refine (finrank_span_le_card (Set.range vSc)).trans ?_
    rw [Set.toFinset_card]
    have hcard : Fintype.card (Set.range vSc) ≤ Fintype.card Cross := Fintype.card_range_le vSc
    exact hcard
  have hCross_card : Fintype.card Cross = ∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1 := by
    dsimp [Cross]
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ => Fintype.card_fin _
  have hprod_eq_rpow :
      ((∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1 : ℕ) : ℝ) = (2 : ℝ) ^ cutWeight (logWeight Q) σ.S := by
    have hcut_eq : cutWeight (logWeight Q) σ.S = ∑ i : σ.S, ∑ j : Sc σ, logWeight Q i.1 j.1 := by
      dsimp [cutWeight]
      rw [← Fintype.sum_prod_type']
      let crossSet := (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ (p.1 ∈ σ.S ↔ p.2 ∉ σ.S))
      have h1 : (∑ x : Fin n × Fin n,
          if x.1 < x.2 ∧ (x.1 ∈ σ.S ↔ x.2 ∉ σ.S) then logWeight Q x.1 x.2 else 0) =
          ∑ p ∈ crossSet, logWeight Q p.1 p.2 := by rw [← Finset.sum_filter]
      have h2 : (∑ i : σ.S, ∑ j : Sc σ, logWeight Q i.1 j.1) =
          ∑ q : σ.S × Sc σ, logWeight Q q.1.1 q.2.1 := (Fintype.sum_prod_type' _).symm
      rw [h1]; erw [h2]
      let e : crossSet ≃ (σ.S × Sc σ) :=
        { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
            let h := (Finset.mem_filter.mp hab).2.2
            if ha : a ∈ σ.S then (⟨a, ha⟩, ⟨b, Finset.mem_compl.mpr (h.mp ha)⟩)
            else (⟨b, by by_contra hb; exact ha (h.mpr hb)⟩,
                  ⟨a, Finset.mem_compl.mpr ha⟩)
          invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ =>
            let ha' : a ∈ σ.S := ha
            let hb' : b ∉ σ.S := Finset.mem_compl.mp hb
            if hab : a < b then
              ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ⟨fun _ => hb', fun _ => ha'⟩⟩⟩
            else
              ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_ne (not_lt.mp hab) (fun (heq : b = a) => hb' (heq ▸ ha')),
                ⟨fun h => absurd h hb', fun h => absurd ha' h⟩⟩⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            have h := (Finset.mem_filter.mp hab).2
            by_cases ha : a ∈ σ.S <;> simp [ha, h.1, not_lt.mpr h.1.le]
          right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
            have ha' : a ∈ σ.S := ha
            have hb' : b ∉ σ.S := Finset.mem_compl.mp hb
            dsimp only
            by_cases hab : a < b
            · rw [dif_pos hab]; dsimp only; rw [dif_pos ha']
            · rw [dif_neg hab]; dsimp only; rw [dif_neg hb'] }
      rw [← Finset.sum_coe_sort crossSet]
      refine Fintype.sum_equiv e (fun p => logWeight Q p.1.1 p.1.2)
        (fun q => logWeight Q q.1.1 q.2.1) fun ⟨⟨a, b⟩, hab⟩ => ?_
      dsimp [e]
      by_cases ha : a ∈ σ.S
      · simp [ha]
      · simp [ha]; exact congrArg (Real.logb 2) (by exact_mod_cast (hQ.1.apply a b).symm)
    rw [hcut_eq, Real.rpow_sum_of_pos zero_lt_two]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_sum_of_pos zero_lt_two]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [logWeight]
    exact (Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast hQ_pos i.1 j.1)).symm
  rw [hCross_card] at hfr_le
  have hR : (flatteningRank σ X : ℝ) ≤ ((∏ i : σ.S, ∏ j : Sc σ, Q i.1 j.1 : ℕ) : ℝ) := by
    exact_mod_cast hfr_le
  rwa [hprod_eq_rpow] at hR

open scoped Classical in
private lemma one_le_tensorSubrankObj_wt {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) :
    1 ≤ Supplement.tensorSubrankObj hn (wt K Q) := by
  rw [le_tensorSubrankObj_iff hn]
  have hQ_pos : ∀ i j : Fin n, 0 < Q i j := fun i j => hQ.2.1 i j
  let z0 : ∀ (i j : Fin n), Fin (Q i j) := fun i j => ⟨0, hQ_pos i j⟩
  let f : ∀ v : Fin n, (wt K Q).V v →ₗ[K] (Fin 1 → K) := fun v =>
    { toFun := fun φ _ => φ (z0 v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  change PiTensorProduct.map f (wt K Q).t = (TensorObj.diagObj K n 1).t
  change PiTensorProduct.map f (∑ lab ∈ Finset.univ.filter
      (fun lab : (i : Fin n) → (j : Fin n) → Fin (Q i j) => IsSymmLabel lab),
      tprod K (fun v => (Pi.single (lab v) (1 : K) : (wt K Q).V v))) = (TensorObj.diagObj K n 1).t
  rw [_root_.map_sum]
  have hz_mem : z0 ∈ Finset.univ.filter
      (fun lab : (i : Fin n) → (j : Fin n) → Fin (Q i j) => IsSymmLabel lab) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  rw [← Finset.sum_subset (s₁ := {z0}) (Finset.singleton_subset_iff.mpr hz_mem)]
  · rw [Finset.sum_singleton]
    erw [PiTensorProduct.map_tprod]
    have hdiag : (TensorObj.diagObj K n 1).t =
        tprod K (fun _ => (Pi.single (0 : Fin 1) (1 : K) : Fin 1 → K)) :=
      Fin.sum_univ_one (fun j => tprod K (fun _ => (Pi.single j (1 : K) : Fin 1 → K)))
    rw [hdiag]
    congr 1; funext v; funext i
    rw [Fin.fin_one_eq_zero i]
    change (Pi.single (z0 v) (1 : K) : (wt K Q).V v) (z0 v) = 1
    simp
  · intro lab _ hne
    rw [Finset.mem_singleton] at hne
    have hex : ∃ v : Fin n, lab v ≠ z0 v := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨v, hv⟩ := hex
    erw [PiTensorProduct.map_tprod]
    refine (PiTensorProduct.tprod K).map_coord_zero v ?_
    funext _
    change (Pi.single (lab v) (1 : K) : (wt K Q).V v) (z0 v) = 0
    simp [hv.symm]

private lemma log_asymptoticSubrank_wt_le_minCut {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) :
    Real.logb 2 (Supplement.tensorAsymptoticSubrank hn (wt K Q)) ≤ Supplement.minCut (logWeight Q) := by
  have haQ_pos : 1 ≤ Supplement.tensorAsymptoticSubrank hn (wt K Q) := by
    have h1 : (1 : ℝ) ≤ (Supplement.tensorSubrankObj hn ((wt K Q).kronPow 1) : ℝ) ^ ((1 : ℝ) / (0 + 1 : ℕ)) := by
      have hsub : 1 ≤ Supplement.tensorSubrankObj hn ((wt K Q).kronPow 1) := by
        refine (one_le_tensorSubrankObj_wt hn hQ).trans (tensorSubrankObj_mono hn ?_)
        rw [TensorObj.kronPow]
        exact kron_one_restrict (wt K Q)
      have hcast : (1 : ℝ) ≤ (Supplement.tensorSubrankObj hn ((wt K Q).kronPow 1) : ℝ) := by
        exact_mod_cast hsub
      simpa using hcast
    exact h1.trans (rpow_tensorSubrankObj_le_asymptoticSubrank hn (wt K Q) le_rfl)
  have hne : Nonempty {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ} := by
    refine ⟨⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, fun h => ?_⟩⟩
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := h ▸ Finset.mem_univ _
    simp at h1
  have hbound : ∀ S : {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ},
      Real.logb 2 (Supplement.tensorAsymptoticSubrank hn (wt K Q)) ≤ cutWeight (logWeight Q) S.1 := by
    intro S
    have hSc : S.1ᶜ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply S.2.2
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ S.1ᶜ := Finset.mem_compl.mpr hx
      rw [hemp] at this; exact Finset.notMem_empty x this
    let σ : Split (Fin n) := ⟨S.1, S.2.1, hSc⟩
    have hcut_nn : 0 ≤ cutWeight (logWeight Q) S.1 := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · dsimp [logWeight]
        exact Real.logb_nonneg one_lt_two (by exact_mod_cast hQ.2.1 i j)
      · exact le_rfl
    have hseq : ∀ N : ℕ,
        (Supplement.tensorSubrankObj hn ((wt K Q).kronPow (N + 1)) : ℝ) ^ ((1 : ℝ) / (N + 1)) ≤
          (2 : ℝ) ^ cutWeight (logWeight Q) S.1 := fun N => by
      have hfr1 := flatteningRank_wt_le (K := K) hQ σ
      have hfr_pow : (flatteningRank σ ((wt K Q).kronPow (N + 1)) : ℝ) ≤
          ((2 : ℝ) ^ cutWeight (logWeight Q) S.1) ^ (N + 1) := by
        rw [flatteningRank_kronPow, Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hfr1 (N + 1)
      have hsub : (Supplement.tensorSubrankObj hn ((wt K Q).kronPow (N + 1)) : ℝ) ≤
          ((2 : ℝ) ^ cutWeight (logWeight Q) S.1) ^ (N + 1) := by
        have h1 : (Supplement.tensorSubrankObj hn ((wt K Q).kronPow (N + 1)) : ℝ) ≤
            (flatteningRank σ ((wt K Q).kronPow (N + 1)) : ℝ) := by
          exact_mod_cast tensorSubrankObj_le_flatteningRank hn σ ((wt K Q).kronPow (N + 1))
        exact h1.trans hfr_pow
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (Supplement.tensorSubrankObj hn ((wt K Q).kronPow (N + 1)) : ℝ) ^ ((1 : ℝ) / (N + 1))
          ≤ (((2 : ℝ) ^ cutWeight (logWeight Q) S.1) ^ (N + 1)) ^ ((1 : ℝ) / (N + 1)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsub (by positivity)
        _ = (2 : ℝ) ^ cutWeight (logWeight Q) S.1 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ cutWeight (logWeight Q) S.1) (N + 1),
              ← Real.rpow_mul (by positivity)]
            push_cast; rw [mul_one_div_cancel hN1.ne', Real.rpow_one]
    have haQ_le : Supplement.tensorAsymptoticSubrank hn (wt K Q) ≤
        (2 : ℝ) ^ cutWeight (logWeight Q) S.1 :=
      ciSup_le hseq
    rwa [Real.logb_le_iff_le_rpow one_lt_two (lt_of_lt_of_le zero_lt_one haQ_pos)]
  exact le_ciInf hbound

/-! ### 2. Degeneration Extraction (`degenerates_of_weights` and Bini Lemma) -/

private lemma sum_antidiagonalTuple_zero {M : Type*} [AddCommMonoid M] {d : ℕ} (f : (Fin d → ℕ) → M) :
    (Finset.Nat.antidiagonalTuple d 0).sum f = f (fun _ => 0) := by
  have heq : Finset.Nat.antidiagonalTuple d 0 = {fun _ => 0} := by
    ext x
    simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, funext_iff]
    constructor
    · intro hx i
      have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
      omega
    · intro hx; simp [hx]
  rw [heq, Finset.sum_singleton]

private lemma card_antidiagonalTuple (d n : ℕ) (hd : 1 ≤ d) :
    (Finset.Nat.antidiagonalTuple d n).card = (n + d - 1).choose (d - 1) := by
  induction d generalizing n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have h1 : Finset.Nat.antidiagonalTuple 1 n = {fun _ => n} := by
        ext x; simp [funext_iff]
      rw [h1, Finset.card_singleton]; simp
    · let S₁ := { x : Fin (m + 2) → ℕ // x ∈ Finset.Nat.antidiagonalTuple (m + 2) n }
      let S₂ := Σ ni : { ni : ℕ × ℕ // ni ∈ antidiagonal n },
        { y : Fin (m + 1) → ℕ // y ∈ Finset.Nat.antidiagonalTuple (m + 1) ni.1.2 }
      let e : S₁ ≃ S₂ :=
        { toFun := fun ⟨x, hx⟩ =>
            ⟨⟨(x 0, ∑ i : Fin (m + 1), x i.succ),
              mem_antidiagonal.mpr <| by
                have hs := Finset.Nat.mem_antidiagonalTuple.mp hx
                rwa [Fin.sum_univ_succ] at hs⟩,
             ⟨fun i => x i.succ, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩⟩
          invFun := fun ⟨ni, y⟩ =>
            ⟨Fin.cons ni.1.1 y.1,
              Finset.Nat.mem_antidiagonalTuple.mpr <| by
                rw [Fin.sum_univ_succ]
                simp only [Fin.cons_zero, Fin.cons_succ]
                rw [Finset.Nat.mem_antidiagonalTuple.mp y.2]
                exact mem_antidiagonal.mp ni.2⟩
          left_inv := fun ⟨x, _⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨y, hy⟩⟩ => by
            have hy_sum : ∑ i : Fin (m + 1), y i = b := Finset.Nat.mem_antidiagonalTuple.mp hy
            have hfn : (fun i : Fin (m + 1) => @Fin.cons (m + 1) (fun _ => ℕ) a y i.succ) = y :=
              funext (Fin.cons_succ (α := fun _ => ℕ) a y)
            have h1 : (@Fin.cons (m + 1) (fun _ => ℕ) a y 0,
                ∑ i : Fin (m + 1), @Fin.cons (m + 1) (fun _ => ℕ) a y i.succ) = (a, b) := by
              simp [hy_sum]
            refine Sigma.ext (Subtype.ext h1) ?_
            refine (Subtype.heq_iff_coe_eq (fun _ => by dsimp; simp [hy_sum])).mpr hfn }
      have hc := Fintype.card_congr e
      rw [Fintype.card_coe, Fintype.card_sigma, Finset.sum_coe_sort (antidiagonal n)
        (fun ni => Fintype.card { y : Fin (m + 1) → ℕ // y ∈ Finset.Nat.antidiagonalTuple (m + 1) ni.2 })] at hc
      have hsum : (∑ ni ∈ antidiagonal n,
          Fintype.card { y : Fin (m + 1) → ℕ // y ∈ Finset.Nat.antidiagonalTuple (m + 1) ni.2 }) =
          ∑ ni ∈ antidiagonal n, (ni.2 + m).choose m := by
        refine Finset.sum_congr rfl fun ni _ => ?_
        rw [Fintype.card_coe, ih ni.2 (by omega)]
        simp
      rw [hsum] at hc
      rw [hc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (y + m).choose m),
        Nat.succ_eq_add_one]
      have hcomb : (∑ j ∈ Finset.range (n + 1), (n - j + m).choose m) =
          ∑ k ∈ Finset.range (n + 1), (k + m).choose m := by
        rw [← Finset.sum_range_reflect (fun k => (k + m).choose m) (n + 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp
      rw [hcomb]
      have hrew : (∑ k ∈ Finset.range (n + 1), (k + m).choose m) =
          ∑ k ∈ Finset.range (n + 1), (m + k).choose m :=
        Finset.sum_congr rfl fun k _ => by rw [add_comm]
      rw [hrew]
      have hhockey : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), (m + k).choose m =
          (m + N + 1).choose (m + 1) := by
        intro N; induction N with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ, iht, show m + (t + 1) = m + t + 1 by omega,
            show m + t + 1 + 1 = (m + t + 1) + 1 by omega, Nat.choose_succ_succ (m + t + 1) m,
            add_comm]
      rw [hhockey n]
      congr 1; omega

/-! ### 3. Loopless Multigraphs, Orthogonal Representations, and Spanning-Tree Diagonal -/

structure LooplessMultigraph (k m : ℕ) where
  src : Fin m → Fin k
  dst : Fin m → Fin k
  src_lt_dst : ∀ e : Fin m, src e < dst e

private def LooplessMultigraph.Incident {k m : ℕ} (H : LooplessMultigraph k m)
    (e : Fin m) (v : Fin k) : Prop :=
  v = H.src e ∨ v = H.dst e

private def LooplessMultigraph.toSimpleGraph {k m : ℕ} (H : LooplessMultigraph k m) :
    SimpleGraph (Fin k) where
  Adj u v := ∃ e : Fin m, (H.src e = u ∧ H.dst e = v) ∨ (H.src e = v ∧ H.dst e = u)
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ => by
    have hlt := H.src_lt_dst e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hlt.ne (h1.trans h2.symm)⟩

private def LooplessMultigraph.Connected {k m : ℕ} (H : LooplessMultigraph k m) : Prop :=
  H.toSimpleGraph.Connected

private def lineGraph {k m : ℕ} (H : LooplessMultigraph k m) : SimpleGraph (Fin m) where
  Adj e f := e ≠ f ∧ ∃ v : Fin k, H.Incident e v ∧ H.Incident f v
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨v, he, hf⟩ := h.2; ⟨v, hf, he⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def properCuts (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter fun S : Finset (Fin k) => S.Nonempty ∧ S ≠ Finset.univ

private lemma properCuts_nonempty {k : ℕ} (hk : 2 ≤ k) : (properCuts k).Nonempty := by
  refine ⟨{⟨0, by omega⟩}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun h => ?_⟩⟩
  have h1 : (⟨1, by omega⟩ : Fin k) ∈ ({⟨0, by omega⟩} : Finset (Fin k)) := h ▸ Finset.mem_univ _
  simp at h1

private lemma singleton_mem_properCuts {k : ℕ} (hk : 2 ≤ k) (v : Fin k) :
    ({v} : Finset (Fin k)) ∈ properCuts k := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, Finset.mem_singleton_self v⟩, fun huniv => ?_⟩
  let w : Fin k := if v.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hw_ne : w ≠ v := by
    dsimp [w]; split_ifs <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega
  exact hw_ne (Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ w))

private def multigraphCutSize {k m : ℕ} (H : LooplessMultigraph k m) (S : Finset (Fin k)) : ℕ :=
  (Finset.univ.filter fun e : Fin m =>
    (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S)).card

private def multigraphMinCut {k m : ℕ} (hk : 2 ≤ k) (H : LooplessMultigraph k m) : ℕ :=
  (properCuts k).inf' (properCuts_nonempty hk) (multigraphCutSize H)

private lemma multigraphCutSize_singleton {k m : ℕ} (H : LooplessMultigraph k m) (v : Fin k) :
    multigraphCutSize H {v} = (Finset.univ.filter fun e : Fin m => H.Incident e v).card := by
  dsimp [multigraphCutSize]; congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  dsimp only [LooplessMultigraph.Incident]
  have hne : H.src e ≠ H.dst e := (H.src_lt_dst e).ne
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact .inl ⟨rfl, hne.symm⟩
    · exact .inr ⟨hne, rfl⟩

private lemma sum_multigraphCutSize_singleton {k m : ℕ} (H : LooplessMultigraph k m) :
    ∑ v : Fin k, multigraphCutSize H {v} = 2 * m := by
  simp_rw [multigraphCutSize_singleton, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have heach : ∀ e : Fin m, (∑ v : Fin k, if H.Incident e v then 1 else 0) = 2 := fun e => by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hset : (Finset.univ.filter fun v : Fin k => H.Incident e v) = {H.src e, H.dst e} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; rfl
    rw [hset, Finset.card_pair (H.src_lt_dst e).ne]
  simp_rw [heach, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]

private lemma exists_crossing_edge_of_connected {k m : ℕ}
    {H : LooplessMultigraph k m} (hconn : H.Connected) {S : Finset (Fin k)}
    (hS : S ∈ properCuts k) :
    ∃ e : Fin m, (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S) := by
  obtain ⟨⟨u, huS⟩, hS_ne⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨v, hvS⟩ : ∃ v : Fin k, v ∉ S := by
    by_contra hall; push Not at hall
    exact hS_ne (Finset.ext fun x => ⟨fun _ => Finset.mem_univ x, fun _ => hall x⟩)
  obtain ⟨w⟩ := hconn.preconnected u v
  have hwalk : ∀ {a b : Fin k} (p : H.toSimpleGraph.Walk a b), a ∈ S → b ∉ S →
      ∃ e : Fin m, (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S) := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a x b hadj p' ih =>
      intro ha hb
      by_cases hx : x ∈ S
      · exact ih hx hb
      · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
        · exact ⟨e, .inl ⟨ha, hx⟩⟩
        · exact ⟨e, .inr ⟨hx, ha⟩⟩
  exact hwalk w huS hvS

private lemma multigraphMinCut_pos_of_connected {k m : ℕ} (hk : 2 ≤ k)
    {H : LooplessMultigraph k m} (hconn : H.Connected) :
    1 ≤ multigraphMinCut hk H := by
  dsimp [multigraphMinCut]
  refine Finset.le_inf' (properCuts_nonempty hk) _ fun S hS => ?_
  obtain ⟨e, he⟩ := exists_crossing_edge_of_connected hconn hS
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩

private abbrev IncEdge {k m : ℕ} (H : LooplessMultigraph k m) (v : Fin k) :=
  {e : Fin m // H.Incident e v}

private noncomputable def multigraphObj (K : Type u) [Field K] {k m : ℕ}
    (H : LooplessMultigraph k m) (q : ℕ) : TensorObj K k where
  V v := (IncEdge H v → Fin q) → K
  fin _ := Module.Finite.pi
  t := ∑ lam : Fin m → Fin q,
    tprod K (fun v => (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (IncEdge H v → Fin q) → K))

private lemma lem_tree_diagonal (K : Type u) [Field K] {k m : ℕ} (hk : 2 ≤ k)
    (H : LooplessMultigraph k m) (hconn : H.Connected) {q : ℕ} (_hq : 1 ≤ q) :
    TensorObj.Restrict (TensorObj.diagObj K k q) (multigraphObj K H q) := by
  let f : ∀ v : Fin k, (multigraphObj K H q).V v →ₗ[K] (Fin q → K) := fun v =>
    { toFun := fun φ c => φ (fun _ => c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  change PiTensorProduct.map f (multigraphObj K H q).t = (TensorObj.diagObj K k q).t
  change PiTensorProduct.map f (∑ lam : Fin m → Fin q,
      tprod K (fun v => (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (IncEdge H v → Fin q) → K))) =
    (TensorObj.diagObj K k q).t
  rw [_root_.map_sum]
  let constLam (c : Fin q) : Fin m → Fin q := fun _ => c
  have hconst_inj : Function.Injective constLam := fun c₁ c₂ h => by
    have : ∃ x : Fin k, True := ⟨⟨0, by omega⟩, trivial⟩
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    obtain ⟨w⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
    cases w with
    | @cons _ u _ hadj _ =>
      obtain ⟨e, _⟩ := hadj
      exact congrFun h e
  have hterm_zero : ∀ lam : Fin m → Fin q, lam ∉ Set.range constLam →
      PiTensorProduct.map f (tprod K (fun v =>
        (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (IncEdge H v → Fin q) → K))) = 0 := by
    intro lam hnot
    have hne : ∃ v : Fin k, ∃ e₁ e₂ : IncEdge H v, lam e₁.1 ≠ lam e₂.1 := by
      by_contra hall; push Not at hall
      have hadj_eq : ∀ u v : Fin k, H.toSimpleGraph.Adj u v →
          ∀ e₁ : IncEdge H u, ∀ e₂ : IncEdge H v, lam e₁.1 = lam e₂.1 := fun u v hadj e₁ e₂ => by
        obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
        · exact (hall _ e₁ ⟨e, .inl rfl⟩).trans (hall _ ⟨e, .inr rfl⟩ e₂)
        · exact (hall _ e₁ ⟨e, .inr rfl⟩).trans (hall _ ⟨e, .inl rfl⟩ e₂)
      have hwalk_eq : ∀ {u v : Fin k} (w : H.toSimpleGraph.Walk u v),
          ∀ e₁ : IncEdge H u, ∀ e₂ : IncEdge H v, lam e₁.1 = lam e₂.1 := by
        intro u v w
        induction w with
        | nil => intro e₁ e₂; exact hall _ e₁ e₂
        | @cons u x v hadj w' ih =>
          intro e₁ e₂
          obtain ⟨e₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
          · exact (hadj_eq _ _ ⟨e₀, .inl ⟨rfl, rfl⟩⟩ e₁ ⟨e₀, .inr rfl⟩).trans (ih ⟨e₀, .inr rfl⟩ e₂)
          · exact (hadj_eq _ _ ⟨e₀, .inr ⟨rfl, rfl⟩⟩ e₁ ⟨e₀, .inl rfl⟩).trans (ih ⟨e₀, .inl rfl⟩ e₂)
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; simp at this
      obtain ⟨w₀⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
      have hex0 : ∃ e₀ : IncEdge H ⟨0, by omega⟩, True := by
        cases w₀ with
        | @cons _ x _ hadj _ =>
          obtain ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := hadj
          · exact ⟨⟨e, .inl h1.symm⟩, trivial⟩
          · exact ⟨⟨e, .inr h2.symm⟩, trivial⟩
      obtain ⟨e₀, _⟩ := hex0
      apply hnot
      refine ⟨lam e₀.1, funext fun e => ?_⟩
      obtain ⟨w⟩ := hconn.preconnected ⟨0, by omega⟩ (H.src e)
      exact hwalk_eq w e₀ ⟨e, .inl rfl⟩
    obtain ⟨v, e₁, e₂, he12⟩ := hne
    erw [PiTensorProduct.map_tprod]
    refine (PiTensorProduct.tprod K).map_coord_zero v ?_
    funext c
    change (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (IncEdge H v → Fin q) → K)
        (fun _ => c) = 0
    rw [Pi.single_eq_of_ne]
    intro heq; apply he12
    have h1 := congrFun heq e₁; have h2 := congrFun heq e₂
    exact h1.symm.trans h2
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image constLam)) (fun lam _ hnot =>
    hterm_zero lam (by simpa using hnot))]
  rw [Finset.sum_image (fun c₁ _ c₂ _ h => hconst_inj h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  erw [PiTensorProduct.map_tprod]
  congr 1; funext v; funext x
  change (Pi.single (fun _ : IncEdge H v => c) (1 : K) : (IncEdge H v → Fin q) → K) (fun _ => x) =
    (Pi.single c (1 : K) : Fin q → K) x
  by_cases hcx : x = c
  · subst hcx; simp
  · have hne : (fun _ : IncEdge H v => x) ≠ (fun _ : IncEdge H v => c) := fun h => by
      have hv_inc : ∃ e : IncEdge H v, True := by
        let w : Fin k := if v.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hvw : v ≠ w := by
          dsimp [w]; split_ifs <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega
        obtain ⟨p⟩ := hconn.preconnected v w
        revert hvw p; generalize w = w'; intro hvw p
        cases p with
        | nil => exact absurd rfl hvw
        | @cons _ u _ hadj _ =>
          obtain ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := hadj
          · exact ⟨⟨e, .inl h1.symm⟩, trivial⟩
          · exact ⟨⟨e, .inr h2.symm⟩, trivial⟩
      obtain ⟨e, _⟩ := hv_inc
      exact hcx (congrFun h e)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hcx]

/-! ### 4. Orthogonal Representations and `lem_integral_orthogonal` -/

private def IsOrthogonalRep {V : Type*} (G : SimpleGraph V) {R : Type*} [CommSemiring R]
    {d : ℕ} (c : V → Fin d → R) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → dotProduct (c u) (c v) = 0

private def IsGeneralPositionOrthogonalRep {V : Type*} (G : SimpleGraph V) (R : Type*)
    [CommRing R] {d : ℕ} (c : V → Fin d → R) : Prop :=
  IsOrthogonalRep G c ∧ ∀ S : Finset V, S.card ≤ d → LinearIndependent R (fun v : S => c v.1)

private noncomputable def nonNbrPrefix {k m : ℕ} (H : LooplessMultigraph k m) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => j < i ∧ ¬ (lineGraph H).Adj j i

private noncomputable def gramProjStep {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) : ℕ → (Fin m → Fin d → K)
  | 0 => f
  | t + 1 =>
    let prev := gramProjStep H f t
    if ht : t < m then
      let i : Fin m := ⟨t, ht⟩
      let B : Matrix {j : Fin m // j ∈ nonNbrPrefix H i} (Fin d) K :=
        Matrix.of fun j r => prev j.1 r
      let G_mat := B * B.transpose
      let z_i : Fin d → K :=
        G_mat.det • (f i) - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ (f i)))
      Function.update prev i z_i
    else prev

private noncomputable def gramProj {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) : Fin m → Fin d → K :=
  gramProjStep H f m

private lemma gramProjStep_stable {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*}
    [CommRing K] (f : Fin m → Fin d → K) {i : Fin m} {t : ℕ} (hit : i.1 < t) :
    gramProjStep H f t i = gramProjStep H f (i.1 + 1) i := by
  induction t, hit using Nat.le_induction with
  | base => rfl
  | succ s _ ih =>
    conv_lhs => dsimp only [gramProjStep]
    split_ifs with hsm
    · have hne : i ≠ ⟨s, hsm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_of_ne hne]
      exact ih
    · exact ih

private lemma gramProj_eq_step {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) (i : Fin m) :
    let B : Matrix {j : Fin m // j ∈ nonNbrPrefix H i} (Fin d) K :=
      Matrix.of fun j r => gramProj H f j.1 r
    let G_mat := B * B.transpose
    gramProj H f i = G_mat.det • (f i) - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ (f i))) := by
  intro B G_mat
  have hstab : gramProj H f i = gramProjStep H f (i.1 + 1) i :=
    gramProjStep_stable H f i.2
  rw [hstab]
  dsimp only [gramProjStep]
  rw [dif_pos i.2]
  have hi_eta : (⟨i.1, i.2⟩ : Fin m) = i := Fin.eta i i.2
  simp only [hi_eta, Function.update_self]
  have hB_eq : (Matrix.of fun (j : {j : Fin m // j ∈ nonNbrPrefix H i}) (r : Fin d) =>
      gramProjStep H f i.1 j.1 r) = B := by
    ext j r
    dsimp only [B, Matrix.of_apply]
    have hj_lt : j.1.1 < i.1 := (Finset.mem_filter.mp j.2).2.1
    rw [gramProj, gramProjStep_stable H f j.1.2, gramProjStep_stable H f hj_lt]
  rw [hB_eq]

private lemma gramProj_isOrthogonalRep {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*}
    [CommRing K] (f : Fin m → Fin d → K) :
    IsOrthogonalRep (lineGraph H) (gramProj H f) := by
  have hpair : ∀ (u i : Fin m), u < i → ¬ (lineGraph H).Adj u i →
      dotProduct (gramProj H f u) (gramProj H f i) = 0 := by
    intro u i hui hna
    have hu_mem : u ∈ nonNbrPrefix H i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hui, hna⟩
    set B : Matrix {j : Fin m // j ∈ nonNbrPrefix H i} (Fin d) K :=
      Matrix.of fun j r => gramProj H f j.1 r
    set G_mat := B * B.transpose
    have hzi := gramProj_eq_step H f i
    dsimp only at hzi
    have hmul0 : (B *ᵥ gramProj H f i) ⟨u, hu_mem⟩ = 0 := by
      rw [hzi, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show B * B.transpose = G_mat from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate G_mat, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, Pi.zero_apply]
    simpa [B, Matrix.mulVec, dotProduct] using hmul0
  intro u v huv hna
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hpair u v hlt hna
  · rw [dotProduct_comm]
    exact hpair v u hgt (mt (lineGraph H).adj_symm hna)

private lemma map_gramProjStep {k m d : ℕ} (H : LooplessMultigraph k m)
    {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (f : Fin m → Fin d → K₁) (t : ℕ) (j : Fin m) (r : Fin d) :
    φ (gramProjStep H f t j r) = gramProjStep H (fun x y => φ (f x y)) t j r := by
  induction t generalizing j r with
  | zero => rfl
  | succ t ih =>
    dsimp only [gramProjStep]
    split_ifs with ht
    · by_cases hji : j = ⟨t, ht⟩
      · subst hji
        simp only [Function.update_self]
        set i : Fin m := ⟨t, ht⟩
        set B₁ : Matrix {x : Fin m // x ∈ nonNbrPrefix H i} (Fin d) K₁ :=
          Matrix.of fun x s => gramProjStep H f t x.1 s
        set B₂ : Matrix {x : Fin m // x ∈ nonNbrPrefix H i} (Fin d) K₂ :=
          Matrix.of fun x s => gramProjStep H (fun x' y' => φ (f x' y')) t x.1 s
        have hB : B₁.map φ = B₂ := by ext x s; exact ih x.1 s
        have hG : φ.mapMatrix (B₁ * B₁.transpose) = B₂ * B₂.transpose := by
          ext a b
          simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_sum, map_mul, ← hB]
        have hdet : φ (B₁ * B₁.transpose).det = (B₂ * B₂.transpose).det := by
          rw [RingHom.map_det φ, hG]
        have hadj : ((B₁ * B₁.transpose).adjugate).map φ = (B₂ * B₂.transpose).adjugate := by
          rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate φ, hG]
        have hmv : ∀ {α β : Type} [Fintype β] (M : Matrix α β K₁) (w : β → K₁) (a : α),
            φ ((M *ᵥ w) a) = ((M.map φ) *ᵥ (fun b => φ (w b))) a := fun M w a => by
          simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
        have hBT : B₁.transpose.map φ = B₂.transpose := by
          rw [← hB]; ext a b; rfl
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hdet]
        congr 1
        rw [hmv B₁.transpose, hBT]
        congr 1; funext x
        rw [hmv (B₁ * B₁.transpose).adjugate, hadj]
        congr 1; funext y
        rw [hmv B₁ (f i) y, hB]
      · simp only [Function.update_of_ne hji]
        exact ih j r
    · exact ih j r

private lemma continuous_matrix_det {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (hM : ∀ i j, Continuous fun x => M x i j) :
    Continuous fun x => (M x).det := by
  simp_rw [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => hM (σ i) i)

private lemma continuous_matrix_adjugate {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (hM : ∀ i j, Continuous fun x => M x i j) (i j : ι) :
    Continuous fun x => (M x).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine continuous_matrix_det fun a b => ?_
  by_cases haj : a = j
  · subst haj; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne haj]; exact hM a b

private lemma continuous_gramProjStep {k m d : ℕ} (H : LooplessMultigraph k m) (t : ℕ) :
    ∀ (j : Fin m) (r : Fin d),
      Continuous fun f : (Fin m → Fin d → ℝ) => gramProjStep H f t j r := by
  induction t with
  | zero => intro j r; exact (continuous_apply r).comp (continuous_apply j)
  | succ t ih =>
    intro j r
    dsimp only [gramProjStep]
    split_ifs with ht
    · by_cases hji : j = ⟨t, ht⟩
      · subst hji
        simp only [Function.update_self]
        set i : Fin m := ⟨t, ht⟩
        let B_fn (f : Fin m → Fin d → ℝ) :
            Matrix {x : Fin m // x ∈ nonNbrPrefix H i} (Fin d) ℝ :=
          Matrix.of fun x s => gramProjStep H f t x.1 s
        let G_fn (f : Fin m → Fin d → ℝ) := B_fn f * (B_fn f).transpose
        have hG_cont : ∀ a b, Continuous fun f => G_fn f a b := fun a b => by
          simp only [G_fn, B_fn, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
          exact continuous_finsetSum _ fun s _ => (ih a.1 s).mul (ih b.1 s)
        have hdet_cont : Continuous fun f => (G_fn f).det := continuous_matrix_det hG_cont
        have hadj_cont : ∀ a b, Continuous fun f => (G_fn f).adjugate a b :=
          fun a b => continuous_matrix_adjugate hG_cont a b
        have hBf_cont : ∀ b, Continuous fun f => (B_fn f *ᵥ f i) b := fun b => by
          simp only [B_fn, Matrix.mulVec, dotProduct, Matrix.of_apply]
          exact continuous_finsetSum _ fun s _ =>
            (ih b.1 s).mul ((continuous_apply s).comp (continuous_apply i))
        have hadj_Bf_cont : ∀ a, Continuous fun f => ((G_fn f).adjugate *ᵥ (B_fn f *ᵥ f i)) a :=
          fun a => by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum _ fun b _ => (hadj_cont a b).mul (hBf_cont b)
        have hBT_cont : Continuous fun f =>
            ((B_fn f).transpose *ᵥ ((G_fn f).adjugate *ᵥ (B_fn f *ᵥ f i))) r := by
          simp only [B_fn, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
          exact continuous_finsetSum _ fun a _ => (ih a.1 r).mul (hadj_Bf_cont a)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact (hdet_cont.mul ((continuous_apply r).comp (continuous_apply i))).sub hBT_cont
      · simp only [Function.update_of_ne hji]
        exact ih j r
    · exact ih j r

private def IsVertexConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (κ : ℕ) : Prop :=
  κ + 1 ≤ Fintype.card V ∧
    ∀ s : Finset V, s.card < κ → (G.induce (s : Set V)ᶜ).Preconnected

private noncomputable def nonNbrPrefixG {m : ℕ} (G : SimpleGraph (Fin m)) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => j < i ∧ ¬ G.Adj j i

private noncomputable def gramProjGStep {m d : ℕ} (G : SimpleGraph (Fin m)) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) : ℕ → (Fin m → Fin d → K)
  | 0 => f
  | t + 1 =>
    let prev := gramProjGStep G f t
    if ht : t < m then
      let i : Fin m := ⟨t, ht⟩
      let B : Matrix {j : Fin m // j ∈ nonNbrPrefixG G i} (Fin d) K :=
        Matrix.of fun j r => prev j.1 r
      let G_mat := B * B.transpose
      let z_i : Fin d → K :=
        G_mat.det • (f i) - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ (f i)))
      Function.update prev i z_i
    else prev

private noncomputable def gramProjG {m d : ℕ} (G : SimpleGraph (Fin m)) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) : Fin m → Fin d → K :=
  gramProjGStep G f m

private lemma gramProjGStep_stable {m d : ℕ} (G : SimpleGraph (Fin m)) {K : Type*}
    [CommRing K] (f : Fin m → Fin d → K) {i : Fin m} {t : ℕ} (hit : i.1 < t) :
    gramProjGStep G f t i = gramProjGStep G f (i.1 + 1) i := by
  induction t, hit using Nat.le_induction with
  | base => rfl
  | succ s _ ih =>
    conv_lhs => dsimp only [gramProjGStep]
    split_ifs with hsm
    · have hne : i ≠ ⟨s, hsm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_of_ne hne]
      exact ih
    · exact ih

private lemma gramProjG_eq_step {m d : ℕ} (G : SimpleGraph (Fin m)) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) (i : Fin m) :
    let B : Matrix {j : Fin m // j ∈ nonNbrPrefixG G i} (Fin d) K :=
      Matrix.of fun j r => gramProjG G f j.1 r
    let G_mat := B * B.transpose
    gramProjG G f i = G_mat.det • (f i) - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ (f i))) := by
  intro B G_mat
  have hstab : gramProjG G f i = gramProjGStep G f (i.1 + 1) i :=
    gramProjGStep_stable G f i.2
  rw [hstab]
  dsimp only [gramProjGStep]
  rw [dif_pos i.2]
  have hi_eta : (⟨i.1, i.2⟩ : Fin m) = i := Fin.eta i i.2
  simp only [hi_eta, Function.update_self]
  have hB_eq : (Matrix.of fun (j : {j : Fin m // j ∈ nonNbrPrefixG G i}) (r : Fin d) =>
      gramProjGStep G f i.1 j.1 r) = B := by
    ext j r
    dsimp only [B, Matrix.of_apply]
    have hj_lt : j.1.1 < i.1 := (Finset.mem_filter.mp j.2).2.1
    rw [gramProjG, gramProjGStep_stable G f j.1.2, gramProjGStep_stable G f hj_lt]
  rw [hB_eq]

private lemma gramProjG_isOrthogonalRep {m d : ℕ} (G : SimpleGraph (Fin m)) {K : Type*}
    [CommRing K] (f : Fin m → Fin d → K) :
    IsOrthogonalRep G (gramProjG G f) := by
  have hpair : ∀ (u i : Fin m), u < i → ¬ G.Adj u i →
      dotProduct (gramProjG G f u) (gramProjG G f i) = 0 := by
    intro u i hui hna
    have hu_mem : u ∈ nonNbrPrefixG G i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hui, hna⟩
    set B : Matrix {j : Fin m // j ∈ nonNbrPrefixG G i} (Fin d) K :=
      Matrix.of fun j r => gramProjG G f j.1 r
    set G_mat := B * B.transpose
    have hzi := gramProjG_eq_step G f i
    dsimp only at hzi
    have hmul0 : (B *ᵥ gramProjG G f i) ⟨u, hu_mem⟩ = 0 := by
      rw [hzi, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show B * B.transpose = G_mat from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate G_mat, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, Pi.zero_apply]
    simpa [B, Matrix.mulVec, dotProduct] using hmul0
  intro u v huv hna
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hpair u v hlt hna
  · rw [dotProduct_comm]
    exact hpair v u hgt (mt G.adj_symm hna)

private lemma map_gramProjGStep {m d : ℕ} (G : SimpleGraph (Fin m))
    {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (f : Fin m → Fin d → K₁) (t : ℕ) (j : Fin m) (r : Fin d) :
    φ (gramProjGStep G f t j r) = gramProjGStep G (fun x y => φ (f x y)) t j r := by
  induction t generalizing j r with
  | zero => rfl
  | succ t ih =>
    dsimp only [gramProjGStep]
    split_ifs with ht
    · by_cases hji : j = ⟨t, ht⟩
      · subst hji
        simp only [Function.update_self]
        set i : Fin m := ⟨t, ht⟩
        set B₁ : Matrix {x : Fin m // x ∈ nonNbrPrefixG G i} (Fin d) K₁ :=
          Matrix.of fun x s => gramProjGStep G f t x.1 s
        set B₂ : Matrix {x : Fin m // x ∈ nonNbrPrefixG G i} (Fin d) K₂ :=
          Matrix.of fun x s => gramProjGStep G (fun x' y' => φ (f x' y')) t x.1 s
        have hB : B₁.map φ = B₂ := by ext x s; exact ih x.1 s
        have hG : φ.mapMatrix (B₁ * B₁.transpose) = B₂ * B₂.transpose := by
          ext a b
          simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_sum, map_mul, ← hB]
        have hdet : φ (B₁ * B₁.transpose).det = (B₂ * B₂.transpose).det := by
          rw [RingHom.map_det φ, hG]
        have hadj : ((B₁ * B₁.transpose).adjugate).map φ = (B₂ * B₂.transpose).adjugate := by
          rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate φ, hG]
        have hmv : ∀ {α β : Type} [Fintype β] (M : Matrix α β K₁) (w : β → K₁) (a : α),
            φ ((M *ᵥ w) a) = ((M.map φ) *ᵥ (fun b => φ (w b))) a := fun M w a => by
          simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
        have hBT : B₁.transpose.map φ = B₂.transpose := by
          rw [← hB]; ext a b; rfl
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hdet]
        congr 1
        rw [hmv B₁.transpose, hBT]
        congr 1; funext x
        rw [hmv (B₁ * B₁.transpose).adjugate, hadj]
        congr 1; funext y
        rw [hmv B₁ (f i) y, hB]
      · simp only [Function.update_of_ne hji]
        exact ih j r
    · exact ih j r

private lemma continuous_gramProjGStep {m d : ℕ} (G : SimpleGraph (Fin m)) (t : ℕ) :
    ∀ (j : Fin m) (r : Fin d),
      Continuous fun f : (Fin m → Fin d → ℝ) => gramProjGStep G f t j r := by
  induction t with
  | zero => intro j r; exact (continuous_apply r).comp (continuous_apply j)
  | succ t ih =>
    intro j r
    dsimp only [gramProjGStep]
    split_ifs with ht
    · by_cases hji : j = ⟨t, ht⟩
      · subst hji
        simp only [Function.update_self]
        set i : Fin m := ⟨t, ht⟩
        let B_fn (f : Fin m → Fin d → ℝ) :
            Matrix {x : Fin m // x ∈ nonNbrPrefixG G i} (Fin d) ℝ :=
          Matrix.of fun x s => gramProjGStep G f t x.1 s
        let G_fn (f : Fin m → Fin d → ℝ) := B_fn f * (B_fn f).transpose
        have hG_cont : ∀ a b, Continuous fun f => G_fn f a b := fun a b => by
          simp only [G_fn, B_fn, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
          exact continuous_finsetSum _ fun s _ => (ih a.1 s).mul (ih b.1 s)
        have hdet_cont : Continuous fun f => (G_fn f).det := continuous_matrix_det hG_cont
        have hadj_cont : ∀ a b, Continuous fun f => (G_fn f).adjugate a b :=
          fun a b => continuous_matrix_adjugate hG_cont a b
        have hBf_cont : ∀ b, Continuous fun f => (B_fn f *ᵥ f i) b := fun b => by
          simp only [B_fn, Matrix.mulVec, dotProduct, Matrix.of_apply]
          exact continuous_finsetSum _ fun s _ =>
            (ih b.1 s).mul ((continuous_apply s).comp (continuous_apply i))
        have hadj_Bf_cont : ∀ a, Continuous fun f => ((G_fn f).adjugate *ᵥ (B_fn f *ᵥ f i)) a :=
          fun a => by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum _ fun b _ => (hadj_cont a b).mul (hBf_cont b)
        have hBT_cont : Continuous fun f =>
            ((B_fn f).transpose *ᵥ ((G_fn f).adjugate *ᵥ (B_fn f *ᵥ f i))) r := by
          simp only [B_fn, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
          exact continuous_finsetSum _ fun a _ => (ih a.1 r).mul (hadj_Bf_cont a)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact (hdet_cont.mul ((continuous_apply r).comp (continuous_apply i))).sub hBT_cont
      · simp only [Function.update_of_ne hji]
        exact ih j r
    · exact ih j r

/-! ### 2. Gram Matrices, Linear Independence, and Connectivity Bounds -/

private noncomputable def gramMat {m d : ℕ} (T : Finset (Fin m))
    (a : Fin m → Fin d → ℝ) : Matrix T T ℝ :=
  Matrix.of fun x y => dotProduct (a x.1) (a y.1)

private lemma continuous_gramMat_det {m d : ℕ} (T : Finset (Fin m)) :
    Continuous fun a : Fin m → Fin d → ℝ => (gramMat T a).det := by
  refine continuous_matrix_det fun x y => ?_
  simp only [gramMat, Matrix.of_apply, dotProduct]
  refine continuous_finsetSum _ fun r _ => ?_
  have hx : Continuous fun a : Fin m → Fin d → ℝ => a x.1 r :=
    (continuous_apply r).comp (continuous_apply x.1)
  have hy : Continuous fun a : Fin m → Fin d → ℝ => a y.1 r :=
    (continuous_apply r).comp (continuous_apply y.1)
  exact hx.mul hy

private lemma gramMat_det_ne_zero_iff {m d : ℕ} (T : Finset (Fin m))
    (a : Fin m → Fin d → ℝ) :
    (gramMat T a).det ≠ 0 ↔ LinearIndependent ℝ (fun x : T => a x.1) := by
  constructor
  · intro hdet
    rw [linearIndependent_iff']
    intro s c hc x hx
    let w : T → ℝ := fun y => if y ∈ s then c y else 0
    have hw0 : gramMat T a *ᵥ w = 0 := by
      funext y
      have h1 : ∑ z : T, (a y.1 ⬝ᵥ a z.1) * (if z ∈ s then c z else 0) =
          a y.1 ⬝ᵥ ∑ z ∈ s, c z • a z.1 := by
        simp only [mul_ite, mul_zero, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (· ∈ s) = s := by ext z; simp
        rw [hfilt, dotProduct_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [dotProduct_smul, smul_eq_mul, mul_comm]
      change ∑ z : T, (a y.1 ⬝ᵥ a z.1) * w z = 0
      dsimp only [w]
      rw [h1, hc, dotProduct_zero]
    have hw_zero := Matrix.eq_zero_of_mulVec_eq_zero hdet hw0
    have hwx := congrFun hw_zero x
    simpa [w, hx] using hwx
  · intro hli hdet0
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hnorm0 : dotProduct (∑ x : T, w x • a x.1) (∑ x : T, w x • a x.1) = 0 := by
      calc dotProduct (∑ x : T, w x • a x.1) (∑ y : T, w y • a y.1)
          = ∑ x : T, w x * ∑ y : T, (a x.1 ⬝ᵥ a y.1) * w y := by
            simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [dotProduct_comm (a y.1) (a x.1)]; ring
        _ = dotProduct w (gramMat T a *ᵥ w) := rfl
        _ = 0 := by rw [hw0, dotProduct_zero]
    have hsum0 : ∑ x : T, w x • a x.1 = 0 := by
      funext r
      have hsq : ∑ s : Fin d, (∑ x : T, w x • a x.1) s ^ 2 = 0 := by
        simpa [dotProduct, sq] using hnorm0
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).mp hsq r (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp hs0
    have hw_all0 := (linearIndependent_iff'.mp hli) Finset.univ w hsum0
    exact hw_ne (funext fun x => hw_all0 x (Finset.mem_univ x))

private lemma linearIndependent_smul_iff {α R M : Type*} [Field R] [AddCommGroup M]
    [Module R M] {v : α → M} {c : α → R} (hc : ∀ x, c x ≠ 0) :
    LinearIndependent R (fun x => c x • v x) ↔ LinearIndependent R v := by
  constructor
  · intro hli
    rw [linearIndependent_iff'] at hli ⊢
    intro s g hg x hx
    have hg' : ∑ y ∈ s, (g y * (c y)⁻¹) • (c y • v y) = 0 := by
      calc ∑ y ∈ s, (g y * (c y)⁻¹) • (c y • v y)
          = ∑ y ∈ s, g y • v y := Finset.sum_congr rfl fun y _ => by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc y), mul_one]
        _ = 0 := hg
    have hres := hli s (fun y => g y * (c y)⁻¹) hg' x hx
    exact (mul_eq_zero.mp hres).resolve_right (inv_ne_zero (hc x))
  · intro hli
    rw [linearIndependent_iff'] at hli ⊢
    intro s g hg x hx
    have hg' : ∑ y ∈ s, (g y * c y) • v y = 0 := by
      calc ∑ y ∈ s, (g y * c y) • v y
          = ∑ y ∈ s, g y • (c y • v y) := Finset.sum_congr rfl fun y _ => mul_smul _ _ _
        _ = 0 := hg
    exact (mul_eq_zero.mp (hli s (fun y => g y * c y) hg' x hx)).resolve_right (hc x)

private lemma nonNbr_card_le_of_connected {m d : ℕ} (G : SimpleGraph (Fin m))
    (hd1 : 1 ≤ d) (hdm : d ≤ m) (hconn : IsVertexConnected G (m - d)) (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => j ≠ i ∧ ¬ G.Adj j i).card ≤ d - 1 := by
  let N_i : Finset (Fin m) := Finset.univ.filter fun j => G.Adj i j
  have hNi_ge : m - d ≤ N_i.card := by
    by_contra hlt; push Not at hlt
    have hcard_ins : (insert i N_i).card < m := by
      calc (insert i N_i).card ≤ N_i.card + 1 := Finset.card_insert_le i N_i
        _ ≤ m - d := hlt
        _ < m := by omega
    obtain ⟨w, hw_not⟩ : ∃ w : Fin m, w ∉ insert i N_i := by
      by_contra hall; push Not at hall
      have heq : insert i N_i = Finset.univ :=
        Finset.ext fun x => ⟨fun _ => Finset.mem_univ x, fun _ => hall x⟩
      rw [heq, Finset.card_fin] at hcard_ins; omega
    have hi_s : i ∉ (N_i : Set (Fin m)) :=
      fun hi => G.loopless.irrefl i (Finset.mem_filter.mp hi).2
    have hw_ne_i : w ≠ i := fun h => hw_not (h ▸ Finset.mem_insert_self i N_i)
    have hw_s : w ∉ (N_i : Set (Fin m)) := fun hw => hw_not (Finset.mem_insert_of_mem hw)
    obtain ⟨p⟩ := hconn.2 N_i hlt ⟨i, hi_s⟩ ⟨w, hw_s⟩
    cases p with
    | nil => exact hw_ne_i rfl
    | @cons _ u _ hadj _ =>
      exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, hadj⟩)
  let M_i : Finset (Fin m) := Finset.univ.filter fun j => j ≠ i ∧ ¬ G.Adj j i
  have hdisj : Disjoint N_i M_i := Finset.disjoint_left.mpr fun j hj1 hj2 =>
    (Finset.mem_filter.mp hj2).2.2 (G.adj_symm (Finset.mem_filter.mp hj1).2)
  have hunion : N_i ∪ M_i = Finset.univ.erase i := by
    ext j; simp only [Finset.mem_union, N_i, M_i, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨hne, _⟩)
      · exact ⟨h.ne', trivial⟩
      · exact ⟨hne, trivial⟩
    · rintro ⟨hne, _⟩
      by_cases h : G.Adj i j
      · exact .inl h
      · exact .inr ⟨hne, mt G.adj_symm h⟩
  have hsum_card : N_i.card + M_i.card = m - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  change M_i.card ≤ d - 1
  omega

/-! ### 3. Topological `GoodSet`, `GPSet`, ATS, and Polynomial Line Interpolation -/

private noncomputable def prefixSet {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j => (σ.symm j).1 < i

private noncomputable def nonNbrPerm {m : ℕ} (G : SimpleGraph (Fin m)) (σ : Equiv.Perm (Fin m))
    (k : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => σ.symm j < k ∧ ¬ G.Adj j (σ k)

private def OrthSet {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) (S : Finset (Fin m)) :
    Set (Fin m → Fin d → ℝ) :=
  {a | ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → dotProduct (a u) (a v) = 0}

private noncomputable def GoodSet {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ)
    (σ : Equiv.Perm (Fin m)) (i : ℕ) : Set (Fin m → Fin d → ℝ) :=
  {a | a ∈ OrthSet G d (prefixSet σ i) ∧
    ∀ (k : Fin m), k.1 < i → a (σ k) ≠ 0 ∧ LinearIndependent ℝ (fun j : nonNbrPerm G σ k => a j.1)}

private def GPSet {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) (S : Finset (Fin m)) :
    Set (Fin m → Fin d → ℝ) :=
  {a | a ∈ OrthSet G d S ∧ ∀ T ⊆ S, T.card ≤ d → LinearIndependent ℝ (fun j : T => a j.1)}

private lemma prefixSet_card {m : ℕ} (σ : Equiv.Perm (Fin m)) {i : ℕ} (him : i ≤ m) :
    (prefixSet σ i).card = i := by
  have himg : prefixSet σ i = (Finset.univ.filter fun k : Fin m => k.1 < i).map σ.toEmbedding := by
    ext j
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨fun h => ⟨σ.symm j, h, σ.apply_symm_apply j⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    simpa using hk
  rw [himg, Finset.card_map]
  have hlt : (Finset.univ.filter fun k : Fin m => k.1 < i) =
      (Finset.range i).attach.map ⟨fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) him⟩,
        fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    refine ⟨fun hk => ⟨k.1, hk, Fin.eta k k.2⟩, ?_⟩
    rintro ⟨x, hx, hkx⟩
    have hval := congrArg Fin.val hkx
    exact hval ▸ hx
  rw [hlt, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma isOpen_goodSet_within_orth {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ)
    (σ : Equiv.Perm (Fin m)) (i : ℕ) :
    ∃ U : Set (Fin m → Fin d → ℝ), IsOpen U ∧
      GoodSet G d σ i = OrthSet G d (prefixSet σ i) ∩ U := by
  let U : Set (Fin m → Fin d → ℝ) :=
    {a | ∀ (k : Fin m), k.1 < i → a (σ k) ≠ 0 ∧ (gramMat (nonNbrPerm G σ k) a).det ≠ 0}
  refine ⟨U, ?_, ?_⟩
  · have hU_eq : U = ⋂ (k : {k : Fin m // k.1 < i}),
        ({a : Fin m → Fin d → ℝ | a (σ k.1) ≠ 0} ∩
         {a | (gramMat (nonNbrPerm G σ k.1) a).det ≠ 0}) := by
      ext a; simp [U]
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun k => IsOpen.inter ?_ ?_
    · exact isOpen_ne.preimage (continuous_apply (σ k.1))
    · exact isOpen_ne.preimage (continuous_gramMat_det (nonNbrPerm G σ k.1))
  · ext a
    simp only [Set.mem_inter_iff, GoodSet, Set.mem_ofPred_eq, U]
    constructor
    · rintro ⟨ha, h⟩
      exact ⟨ha, fun k hk => ⟨(h k hk).1, (gramMat_det_ne_zero_iff _ a).mpr (h k hk).2⟩⟩
    · rintro ⟨ha, h⟩
      exact ⟨ha, fun k hk => ⟨(h k hk).1, (gramMat_det_ne_zero_iff _ a).mp (h k hk).2⟩⟩

private lemma gpSet_subset_goodSet {m d : ℕ} (G : SimpleGraph (Fin m))
    (hd1 : 1 ≤ d) (hdm : d ≤ m) (hconn : IsVertexConnected G (m - d))
    (σ : Equiv.Perm (Fin m)) (i : ℕ) :
    GPSet G d (prefixSet σ i) ⊆ GoodSet G d σ i := by
  rintro a ⟨horth, hgp⟩
  refine ⟨horth, fun k hk => ⟨?_, ?_⟩⟩
  · have hmem : σ k ∈ prefixSet σ i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩
    have hli := hgp {σ k} (Finset.singleton_subset_iff.mpr hmem) (by simpa using hd1)
    intro hzero
    have := hli.ne_zero (⟨σ k, Finset.mem_singleton_self _⟩ : ({σ k} : Finset (Fin m)))
    exact this hzero
  · have hsub : nonNbrPerm G σ k ⊆ prefixSet σ i := fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_trans hj' hk⟩
    have hcard : (nonNbrPerm G σ k).card ≤ d := by
      have hsub_all : nonNbrPerm G σ k ⊆ Finset.univ.filter fun j => j ≠ σ k ∧ ¬ G.Adj j (σ k) := by
        intro j hj
        obtain ⟨_, hlt, hna⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, hna⟩
        intro heq; subst heq; simp at hlt
      have hle := (Finset.card_le_card hsub_all).trans (nonNbr_card_le_of_connected G hd1 hdm hconn (σ k))
      omega
    exact hgp (nonNbrPerm G σ k) hsub hcard

private def ATSRel {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  A ⊆ closure (A ∩ B) ∧ B ⊆ closure (A ∩ B)

private lemma atsRel_symm {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : ATSRel A B) : ATSRel B A := by
  rw [ATSRel, Set.inter_comm]; exact ⟨h.2, h.1⟩

private lemma atsRel_trans_open {X : Type*} [TopologicalSpace X]
    {S A B C : Set X} (hA : ∃ U, IsOpen U ∧ A = S ∩ U)
    (hB : ∃ U, IsOpen U ∧ B = S ∩ U) (hC : ∃ U, IsOpen U ∧ C = S ∩ U)
    (hAB : ATSRel A B) (hBC : ATSRel B C) : ATSRel A C := by
  obtain ⟨UA, hUA, rfl⟩ := hA
  obtain ⟨UB, hUB, rfl⟩ := hB
  obtain ⟨UC, hUC, rfl⟩ := hC
  have step : ∀ (U₁ U₂ U₃ : Set X), IsOpen U₁ → IsOpen U₂ → IsOpen U₃ →
      S ∩ U₁ ⊆ closure ((S ∩ U₁) ∩ (S ∩ U₂)) →
      S ∩ U₂ ⊆ closure ((S ∩ U₂) ∩ (S ∩ U₃)) →
      S ∩ U₁ ⊆ closure ((S ∩ U₁) ∩ (S ∩ U₃)) := by
    intro U₁ U₂ U₃ h1 h2 h3 h12 h23 x hx
    rw [mem_closure_iff]
    intro W hW hxW
    have hx12 := h12 hx
    rw [mem_closure_iff] at hx12
    obtain ⟨y, hyW, hy1, hy2⟩ := hx12 (W ∩ U₁) (hW.inter h1) ⟨hxW, hx.2⟩
    have hy23 := h23 hy2
    rw [mem_closure_iff] at hy23
    obtain ⟨z, hzW, _, hz3⟩ := hy23 (W ∩ U₁ ∩ U₂) ((hW.inter h1).inter h2) ⟨hyW, hy2.2⟩
    exact ⟨z, hzW.1.1, ⟨hz3.1, hzW.1.2⟩, hz3⟩
  refine ⟨step UA UB UC hUA hUB hUC hAB.1 hBC.1, ?_⟩
  have h2 := step UC UB UA hUC hUB hUA (atsRel_symm hBC).1 (atsRel_symm hAB).1
  rwa [Set.inter_comm (S ∩ UC) (S ∩ UA)] at h2

private noncomputable def gramProjPerm {m d : ℕ} (G : SimpleGraph (Fin m))
    (σ : Equiv.Perm (Fin m)) {K : Type*} [CommRing K] (f : Fin m → Fin d → K) :
    Fin m → Fin d → K :=
  fun v => gramProjG (G.comap σ) (fun r => f (σ r)) (σ.symm v)

private lemma gramProjPerm_isOrth {m d : ℕ} (G : SimpleGraph (Fin m))
    (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin d → ℝ) :
    gramProjPerm G σ f ∈ OrthSet G d Finset.univ := by
  intro u _ v _ huv hna
  have horth := gramProjG_isOrthogonalRep (G.comap σ) (fun r => f (σ r))
    (σ.symm.injective.ne huv) (by simpa [SimpleGraph.comap_adj] using hna)
  exact horth

private lemma gramProjPerm_scale_of_good {m d : ℕ} (G : SimpleGraph (Fin m))
    (σ : Equiv.Perm (Fin m)) (i : ℕ) {a : Fin m → Fin d → ℝ}
    (ha : a ∈ GoodSet G d σ i) :
    ∃ c : Fin m → ℝ, (∀ v, c v ≠ 0) ∧ ∀ v ∈ prefixSet σ i, gramProjPerm G σ a v = c v • a v := by
  have hstep : ∀ t : ℕ, ∀ k : Fin m, k.1 < t → k.1 < i →
      ∃ c_k : ℝ, c_k ≠ 0 ∧ gramProjGStep (G.comap σ) (fun r => a (σ r)) t k = c_k • a (σ k) := by
    intro t
    induction t with
    | zero => intro k hk; omega
    | succ t ih =>
      intro k hkt hki
      dsimp only [gramProjGStep]
      split_ifs with ht
      · by_cases hjk : k = ⟨t, ht⟩
        · subst hjk
          simp only [Function.update_self]
          set k₀ : Fin m := ⟨t, ht⟩
          set B : Matrix {j : Fin m // j ∈ nonNbrPrefixG (G.comap σ) k₀} (Fin d) ℝ :=
            Matrix.of fun j r => gramProjGStep (G.comap σ) (fun r => a (σ r)) t j.1 r
          set G_mat := B * B.transpose
          have hj_scale : ∀ j : {j : Fin m // j ∈ nonNbrPrefixG (G.comap σ) k₀},
              ∃ cj : ℝ, cj ≠ 0 ∧ gramProjGStep (G.comap σ) (fun r => a (σ r)) t j.1 = cj • a (σ j.1) := by
            intro j
            have hj_lt : j.1.1 < t := (Finset.mem_filter.mp j.2).2.1
            exact ih j.1 hj_lt (lt_trans hj_lt hki)
          choose cj hcj_ne hcj_eq using hj_scale
          have hmem_perm : ∀ j : {j : Fin m // j ∈ nonNbrPrefixG (G.comap σ) k₀},
              σ j.1 ∈ nonNbrPerm G σ k₀ := by
            intro j
            obtain ⟨_, hj_lt, hj_na⟩ := Finset.mem_filter.mp j.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj_lt,
              by simpa [SimpleGraph.comap_adj] using hj_na⟩
          have hli_a : LinearIndependent ℝ (fun j : nonNbrPerm G σ k₀ => a j.1) :=
            (ha.2 k₀ hki).2
          let emb : {j : Fin m // j ∈ nonNbrPrefixG (G.comap σ) k₀} ↪ nonNbrPerm G σ k₀ :=
            ⟨fun j => ⟨σ j.1, hmem_perm j⟩, fun j₁ j₂ h =>
              Subtype.ext (σ.injective (Subtype.mk.inj h))⟩
          have hli_sub : LinearIndependent ℝ
              (fun j : {j : Fin m // j ∈ nonNbrPrefixG (G.comap σ) k₀} => a (σ j.1)) :=
            hli_a.comp emb emb.injective
          have hli_B : LinearIndependent ℝ
              (fun j : {j : Fin m // j ∈ nonNbrPrefixG (G.comap σ) k₀} =>
                gramProjGStep (G.comap σ) (fun r => a (σ r)) t j.1) := by
            rw [linearIndependent_iff'] at hli_sub ⊢
            intro s g hg j hj
            have hg' : ∑ x ∈ s, (g x * cj x) • a (σ x.1) = 0 := by
              calc ∑ x ∈ s, (g x * cj x) • a (σ x.1)
                  = ∑ x ∈ s, g x • (cj x • a (σ x.1)) :=
                    Finset.sum_congr rfl fun x _ => mul_smul _ _ _
                _ = ∑ x ∈ s, g x • gramProjGStep (G.comap σ) (fun r => a (σ r)) t x.1 :=
                    Finset.sum_congr rfl fun x _ => by rw [← hcj_eq x]
                _ = 0 := hg
            exact (mul_eq_zero.mp (hli_sub s (fun x => g x * cj x) hg' j hj)).resolve_right
              (hcj_ne j)
          have hG_det_ne : G_mat.det ≠ 0 := by
            intro hdet0
            obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
            have hnorm0 : dotProduct (B.transpose *ᵥ w) (B.transpose *ᵥ w) = 0 := by
              have hid : dotProduct (B.transpose *ᵥ w) (B.transpose *ᵥ w) =
                  dotProduct w (G_mat *ᵥ w) := by
                simp only [G_mat, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
                  Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ =>
                  Finset.sum_congr rfl fun r _ => by ring
              rw [hid, hw0, dotProduct_zero]
            have hBTw0 : ∑ j, w j • B j = 0 := by
              funext r
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              have hsq : ∑ s : Fin d, (B.transpose *ᵥ w) s ^ 2 = 0 := by
                simpa [dotProduct, sq] using hnorm0
              have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).mp hsq r (Finset.mem_univ r)
              have hval0 := sq_eq_zero_iff.mp hs0
              simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hval0
            exact hw_ne (funext fun j => (linearIndependent_iff'.mp hli_B) Finset.univ w hBTw0 j (Finset.mem_univ j))
          have hBa0 : B *ᵥ a (σ k₀) = 0 := by
            funext j
            have hj_lt : j.1.1 < k₀.1 := (Finset.mem_filter.mp j.2).2.1
            have hj_na : ¬ G.Adj (σ j.1) (σ k₀) := by
              simpa [SimpleGraph.comap_adj] using (Finset.mem_filter.mp j.2).2.2
            have hj_mem : σ j.1 ∈ prefixSet σ i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using lt_trans hj_lt hki⟩
            have hk_mem : σ k₀ ∈ prefixSet σ i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hki⟩
            have hne : σ j.1 ≠ σ k₀ := fun h => hj_lt.ne (congrArg Fin.val (σ.injective h))
            have horth := ha.1 (σ j.1) hj_mem (σ k₀) hk_mem hne hj_na
            have hrow : (fun r => B j r) = cj j • a (σ j.1) := hcj_eq j
            change dotProduct (fun r => B j r) (a (σ k₀)) = 0
            rw [hrow, smul_dotProduct, horth, smul_zero]
          refine ⟨G_mat.det, hG_det_ne, ?_⟩
          rw [hBa0, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
        · rw [Function.update_of_ne hjk]
          exact ih k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hkt) (fun h => hjk (Fin.ext h))) hki
      · exact ih k (by omega) hki
  have hfn : ∀ v : Fin m, ∃ c : ℝ, c ≠ 0 ∧
      (v ∈ prefixSet σ i → gramProjPerm G σ a v = c • a v) := by
    intro v
    by_cases hv : v ∈ prefixSet σ i
    · have hv' : (σ.symm v).1 < i := (Finset.mem_filter.mp hv).2
      obtain ⟨c, hc_ne, hc_eq⟩ := hstep m (σ.symm v) (σ.symm v).2 hv'
      refine ⟨c, hc_ne, fun _ => ?_⟩
      simpa [gramProjPerm, gramProjG] using hc_eq
    · exact ⟨1, one_ne_zero, fun hv' => absurd hv' hv⟩
  choose c hc_ne hc_eq using hfn
  exact ⟨c, hc_ne, hc_eq⟩

private lemma poly_line_dense_goodSet {m d : ℕ} (G : SimpleGraph (Fin m))
    (σ : Equiv.Perm (Fin m)) (i : ℕ)
    (T : Finset (Fin m)) (hT_sub : T ⊆ prefixSet σ i)
    (hnonempty : ∃ a₁ ∈ GoodSet G d σ i, (gramMat T a₁).det ≠ 0) :
    GoodSet G d σ i ⊆ closure {a ∈ GoodSet G d σ i | (gramMat T a).det ≠ 0} := by
  obtain ⟨a₁, ha₁_good, ha₁_det⟩ := hnonempty
  obtain ⟨U, hU_open, hGood_eq⟩ := isOpen_goodSet_within_orth G d σ i
  intro a₀ ha₀
  obtain ⟨c₀, hc₀_ne, hc₀_eq⟩ := gramProjPerm_scale_of_good G σ i ha₀
  obtain ⟨c₁, hc₁_ne, hc₁_eq⟩ := gramProjPerm_scale_of_good G σ i ha₁_good
  let a_fn (t : ℝ) (v : Fin m) (r : Fin d) : ℝ :=
    if v ∈ prefixSet σ i then
      (c₀ v)⁻¹ * gramProjPerm G σ (fun w s => (1 - t) * a₀ w s + t * a₁ w s) v r
    else a₀ v r
  have ha_orth : ∀ t, a_fn t ∈ OrthSet G d (prefixSet σ i) := by
    intro t u hu v hv huv hna
    have horth := gramProjPerm_isOrth G σ (fun w s => (1 - t) * a₀ w s + t * a₁ w s)
      u (Finset.mem_univ u) v (Finset.mem_univ v) huv hna
    change dotProduct (a_fn t u) (a_fn t v) = 0
    simp only [a_fn, hu, hv, ↓reduceIte, dotProduct] at horth ⊢
    calc ∑ r : Fin d, ((c₀ u)⁻¹ * gramProjPerm G σ _ u r) * ((c₀ v)⁻¹ * gramProjPerm G σ _ v r)
        = (c₀ u)⁻¹ * (c₀ v)⁻¹ * ∑ r : Fin d, gramProjPerm G σ _ u r * gramProjPerm G σ _ v r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [horth, mul_zero]
  have ha0 : a_fn 0 = a₀ := by
    ext v r
    dsimp only [a_fn]
    split_ifs with hv
    · have h0 : (fun w s => (1 - (0 : ℝ)) * a₀ w s + 0 * a₁ w s) = a₀ := by
        ext w s; ring
      rw [h0]
      have := congrFun (hc₀_eq v hv) r
      simp [this, hc₀_ne v]
    · rfl
  have ha1_det : (gramMat T (a_fn 1)).det ≠ 0 := by
    rw [gramMat_det_ne_zero_iff]
    have hli1 : LinearIndependent ℝ (fun x : T => a₁ x.1) :=
      (gramMat_det_ne_zero_iff T a₁).mp ha₁_det
    have hfn_eq : (fun x : T => a_fn 1 x.1) =
        fun x : T => ((c₀ x.1)⁻¹ * c₁ x.1) • a₁ x.1 := by
      funext x; ext r
      have hx_mem : x.1 ∈ prefixSet σ i := hT_sub x.2
      have h1 : (fun w s => (1 - (1 : ℝ)) * a₀ w s + 1 * a₁ w s) = a₁ := by
        ext w s; ring
      dsimp only [a_fn]
      rw [if_pos hx_mem, h1]
      have := congrFun (hc₁_eq x.1 hx_mem) r
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this]; ring
    have h_smul : LinearIndependent ℝ (fun x : T => ((c₀ x.1)⁻¹ * c₁ x.1) • a₁ x.1) :=
      (linearIndependent_smul_iff (v := fun x : T => a₁ x.1)
        (c := fun x : T => (c₀ x.1)⁻¹ * c₁ x.1)
        fun x => mul_ne_zero (inv_ne_zero (hc₀_ne x.1)) (hc₁_ne x.1)).mpr hli1
    rwa [hfn_eq]
  let f_poly (w : Fin m) (s : Fin d) : Polynomial ℝ :=
    (1 - Polynomial.X) * Polynomial.C (a₀ w s) + Polynomial.X * Polynomial.C (a₁ w s)
  let M_poly : Matrix T T (Polynomial ℝ) := Matrix.of fun x y =>
    ∑ r : Fin d,
      (Polynomial.C (c₀ x.1)⁻¹ * gramProjPerm G σ f_poly x.1 r) *
      (Polynomial.C (c₀ y.1)⁻¹ * gramProjPerm G σ f_poly y.1 r)
  let P_poly : Polynomial ℝ := M_poly.det
  have hP_eval : ∀ t : ℝ, P_poly.eval t = (gramMat T (a_fn t)).det := by
    intro t
    have hf_eq : (fun x y => (Polynomial.evalRingHom t) (f_poly (σ x) y)) =
        fun x y => (1 - t) * a₀ (σ x) y + t * a₁ (σ x) y := by
      ext x y
      simp only [f_poly, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    have heval_step : ∀ v r, Polynomial.eval t (gramProjPerm G σ f_poly v r) =
        gramProjPerm G σ (fun w s => (1 - t) * a₀ w s + t * a₁ w s) v r := fun v r => by
      change (Polynomial.evalRingHom t) (gramProjG (G.comap σ) (fun r' => f_poly (σ r')) (σ.symm v) r) = _
      rw [gramProjG, map_gramProjGStep (G.comap σ) (Polynomial.evalRingHom t)
        (fun r' => f_poly (σ r')) m (σ.symm v) r, hf_eq]
      rfl
    have hmap : (Polynomial.evalRingHom t).mapMatrix M_poly = gramMat T (a_fn t) := by
      ext x y
      change (Polynomial.evalRingHom t) (M_poly x y) = dotProduct (a_fn t x.1) (a_fn t y.1)
      simp only [M_poly, Matrix.of_apply, dotProduct, a_fn, if_pos (hT_sub x.2),
        if_pos (hT_sub y.2), map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_mul, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_C, heval_step x.1 r, heval_step y.1 r]
    change (Polynomial.evalRingHom t) M_poly.det = _
    rw [RingHom.map_det, hmap]
  have hP_ne : P_poly ≠ 0 := by
    intro h0
    have := hP_eval 1
    rw [h0, Polynomial.eval_zero] at this
    exact ha1_det this.symm
  have ha_cont : Continuous a_fn := by
    rw [continuous_pi_iff]; intro v
    rw [continuous_pi_iff]; intro r
    dsimp only [a_fn]
    split_ifs with hv
    · refine continuous_const.mul ?_
      refine (continuous_gramProjGStep (G.comap σ) m (σ.symm v) r).comp ?_
      rw [continuous_pi_iff]; intro w
      rw [continuous_pi_iff]; intro s
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    · exact continuous_const
  rw [mem_closure_iff]
  intro W hW ha₀W
  have ha₀U : a₀ ∈ U := ((hGood_eq ▸ ha₀) : a₀ ∈ OrthSet G d (prefixSet σ i) ∩ U).2
  have hpre_open : IsOpen (a_fn ⁻¹' (W ∩ U)) := (hW.inter hU_open).preimage ha_cont
  have h0_mem : (0 : ℝ) ∈ a_fn ⁻¹' (W ∩ U) := by
    rw [Set.mem_preimage, ha0]; exact ⟨ha₀W, ha₀U⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
  have hIoo_inf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ_pos
  obtain ⟨t, ht_Ioo, ht_nroot⟩ := (hIoo_inf.sdiff P_poly.roots.finite_toSet).nonempty
  have ht_WU : a_fn t ∈ W ∩ U := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]
    exact ht_Ioo.2
  have ht_det : (gramMat T (a_fn t)).det ≠ 0 := by
    rw [← hP_eval t]
    intro hrt
    exact ht_nroot (by simp [Polynomial.mem_roots hP_ne, hrt])
  have ht_good : a_fn t ∈ GoodSet G d σ i := by
    rw [hGood_eq]
    exact ⟨ha_orth t, ht_WU.2⟩
  exact ⟨a_fn t, ht_WU.1, ht_good, ht_det⟩

private lemma goodSet_base_d {m d : ℕ} (G : SimpleGraph (Fin m))
    (hd1 : 1 ≤ d) (hdm : d ≤ m) (hconn : IsVertexConnected G (m - d))
    (σ : Equiv.Perm (Fin m)) :
    (GPSet G d (prefixSet σ d)).Nonempty ∧
      GoodSet G d σ d ⊆ closure (GPSet G d (prefixSet σ d)) := by
  let G' := G.comap σ
  let f₀ : Fin m → Fin d → ℝ := fun k s => if k.1 = s.1 then 1 else 0
  let b : Fin m → Fin d → ℝ := gramProjG G' f₀
  have htri : ∀ t : ℕ, t ≤ d →
      ∀ k : Fin m, k.1 < t →
        (∀ s : Fin d, k.1 < s.1 → b k s = 0) ∧
        ∀ (hkd : k.1 < d), b k ⟨k.1, hkd⟩ ≠ 0 := by
    intro t ht
    induction t with
    | zero => intro k hk; omega
    | succ t ih =>
      intro k hk
      by_cases hkt : k.1 < t
      · exact ih (Nat.le_of_succ_le ht) k hkt
      · have hkeq : k.1 = t := by omega
        let B : Matrix {j : Fin m // j ∈ nonNbrPrefixG G' k} (Fin d) ℝ :=
          Matrix.of fun j r => b j.1 r
        let G_mat := B * B.transpose
        have hli_B : LinearIndependent ℝ (fun j : {j : Fin m // j ∈ nonNbrPrefixG G' k} => b j.1) := by
          rw [linearIndependent_iff']
          intro S c hc x hx
          by_contra hcx
          have hex_max : ∃ y ∈ S, c y ≠ 0 ∧ ∀ z ∈ S, y.1 < z.1 → c z = 0 := by
            let S_ne := S.filter fun y => c y ≠ 0
            have hne : S_ne.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hcx⟩⟩
            obtain ⟨y, hy_mem, hy_max⟩ := S_ne.exists_max_image (fun y => y.1.1) hne
            refine ⟨y, (Finset.mem_filter.mp hy_mem).1, (Finset.mem_filter.mp hy_mem).2, ?_⟩
            intro z hzS hyz
            by_contra hcz
            have hz_le := hy_max z (Finset.mem_filter.mpr ⟨hzS, hcz⟩)
            exact (Fin.lt_def.mp hyz).not_ge hz_le
          obtain ⟨y, hyS, hcy_ne, hy_top⟩ := hex_max
          have hy_lt : y.1.1 < t := by
            have := (Finset.mem_filter.mp y.2).2.1
            omega
          have hy_lt_d : y.1.1 < d := by omega
          have hy_ne := (ih (Nat.le_of_succ_le ht) y.1 hy_lt).2 hy_lt_d
          let yd : Fin d := ⟨y.1.1, hy_lt_d⟩
          have heval := congrFun hc yd
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
          have hsum_single : ∑ z ∈ S, c z * b z.1 yd = c y * b y.1 yd := by
            refine Finset.sum_eq_single y ?_ (fun hy' => absurd hyS hy')
            intro z hzS hzy
            rcases lt_or_gt_of_ne (fun h => hzy (Subtype.ext (Fin.ext h))) with hlt | hgt
            · have hz_lt : z.1.1 < t := by
                have := (Finset.mem_filter.mp z.2).2.1
                omega
              have hz_zero := (ih (Nat.le_of_succ_le ht) z.1 hz_lt).1 yd hlt
              rw [hz_zero, mul_zero]
            · have hylt : y.1 < z.1 := hgt
              rw [hy_top z hzS hylt, zero_mul]
          rw [hsum_single] at heval
          exact (mul_ne_zero hcy_ne hy_ne) heval
        have hG_det_ne : G_mat.det ≠ 0 := by
          intro hdet0
          obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
          have hnorm0 : dotProduct (B.transpose *ᵥ w) (B.transpose *ᵥ w) = 0 := by
            have hid : dotProduct (B.transpose *ᵥ w) (B.transpose *ᵥ w) =
                dotProduct w (G_mat *ᵥ w) := by
              simp only [G_mat, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
                Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j₂ _ =>
                Finset.sum_congr rfl fun r _ => by ring
            rw [hid, hw0, dotProduct_zero]
          have hBTw0 : ∑ j, w j • b j.1 = 0 := by
            funext r
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            have hsq : ∑ s : Fin d, (B.transpose *ᵥ w) s ^ 2 = 0 := by
              simpa [dotProduct, sq] using hnorm0
            have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).mp hsq r (Finset.mem_univ r)
            have hval0 := sq_eq_zero_iff.mp hs0
            simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hval0
          exact hw_ne (funext fun j => (linearIndependent_iff'.mp hli_B) Finset.univ w hBTw0 j (Finset.mem_univ j))
        have hstep_k := gramProjG_eq_step G' f₀ k
        dsimp only at hstep_k
        have hB_vanish : ∀ s : Fin d, k.1 ≤ s.1 → ∀ j : {j : Fin m // j ∈ nonNbrPrefixG G' k}, b j.1 s = 0 := by
          intro s hs j
          have hj_lt : j.1.1 < t := by have := (Finset.mem_filter.mp j.2).2.1; omega
          exact (ih (Nat.le_of_succ_le ht) j.1 hj_lt).1 s (lt_of_lt_of_le hj_lt (by omega))
        refine ⟨fun s hs => ?_, fun hkd => ?_⟩
        · have hne : k.1 ≠ s.1 := hs.ne
          have hfk : f₀ k s = 0 := by simp [f₀, hne]
          have hBT : (B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ f₀ k))) s = 0 := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply]
            exact Finset.sum_eq_zero fun j _ => by rw [hB_vanish s hs.le j, zero_mul]
          have hs_eq := congrFun hstep_k s
          change b k s = (G_mat.det • f₀ k - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ f₀ k))) s at hs_eq
          rw [hs_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfk, mul_zero, hBT, sub_zero]
        · let k_d : Fin d := ⟨k.1, hkd⟩
          have hfk : f₀ k k_d = 1 := by simp [f₀, k_d]
          have hBT : (B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ f₀ k))) k_d = 0 := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply]
            exact Finset.sum_eq_zero fun j _ => by rw [hB_vanish k_d le_rfl j, zero_mul]
          have hs_eq := congrFun hstep_k k_d
          change b k k_d = (G_mat.det • f₀ k - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ f₀ k))) k_d at hs_eq
          rw [hs_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfk, mul_one, hBT, sub_zero]
          exact hG_det_ne
  let a₁ : Fin m → Fin d → ℝ := fun v => b (σ.symm v)
  have ha₁_orth : a₁ ∈ OrthSet G d (prefixSet σ d) := by
    intro u _ v _ huv hna
    exact gramProjG_isOrthogonalRep G' f₀ (σ.symm.injective.ne huv)
      (by simpa [G', SimpleGraph.comap_adj] using hna)
  have ha₁_li_all : LinearIndependent ℝ (fun x : prefixSet σ d => a₁ x.1) := by
    rw [linearIndependent_iff']
    intro S c hc x hx
    by_contra hcx
    let S_ne := S.filter fun y => c y ≠ 0
    have hne : S_ne.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hcx⟩⟩
    obtain ⟨y, hy_mem, hy_max⟩ := S_ne.exists_max_image (fun y => (σ.symm y.1).1) hne
    have hyS := (Finset.mem_filter.mp hy_mem).1
    have hcy_ne := (Finset.mem_filter.mp hy_mem).2
    have hy_lt : (σ.symm y.1).1 < d := (Finset.mem_filter.mp y.2).2
    have hy_ne := (htri d le_rfl (σ.symm y.1) hy_lt).2 hy_lt
    let yd : Fin d := ⟨(σ.symm y.1).1, hy_lt⟩
    have heval := congrFun hc yd
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hsum_single : ∑ z ∈ S, c z * a₁ z.1 yd = c y * a₁ y.1 yd := by
      refine Finset.sum_eq_single y ?_ (fun hy' => absurd hyS hy')
      intro z hzS hzy
      rcases lt_or_gt_of_ne (fun h => hzy (Subtype.ext (σ.symm.injective (Fin.ext h)))) with hlt | hgt
      · have hz_lt : (σ.symm z.1).1 < d := (Finset.mem_filter.mp z.2).2
        have hz_zero := (htri d le_rfl (σ.symm z.1) hz_lt).1 yd hlt
        change c z * b (σ.symm z.1) yd = 0
        rw [hz_zero, mul_zero]
      · by_contra hcz
        have hcz0 : c z ≠ 0 := fun h => hcz (by rw [h, zero_mul])
        have hz_le := hy_max z (Finset.mem_filter.mpr ⟨hzS, hcz0⟩)
        omega
    rw [hsum_single] at heval
    exact (mul_ne_zero hcy_ne hy_ne) heval
  have ha₁_gp : a₁ ∈ GPSet G d (prefixSet σ d) := by
    refine ⟨ha₁_orth, fun T hT_sub _ => ?_⟩
    let emb : T ↪ prefixSet σ d := ⟨fun x => ⟨x.1, hT_sub x.2⟩,
      fun x₁ x₂ h => Subtype.ext (Subtype.mk.inj h)⟩
    exact ha₁_li_all.comp emb emb.injective
  refine ⟨⟨a₁, ha₁_gp⟩, ?_⟩
  have hsub_dense := poly_line_dense_goodSet G σ d (prefixSet σ d) Finset.Subset.rfl
    ⟨a₁, gpSet_subset_goodSet G hd1 hdm hconn σ d ha₁_gp,
      (gramMat_det_ne_zero_iff (prefixSet σ d) a₁).mpr ha₁_li_all⟩
  refine hsub_dense.trans (closure_mono ?_)
  rintro a ⟨⟨horth, _⟩, hdet⟩
  refine ⟨horth, fun T hT_sub _ => ?_⟩
  have hli_all := (gramMat_det_ne_zero_iff (prefixSet σ d) a).mp hdet
  let emb : T ↪ prefixSet σ d := ⟨fun x => ⟨x.1, hT_sub x.2⟩,
    fun x₁ x₂ h => Subtype.ext (Subtype.mk.inj h)⟩
  exact hli_all.comp emb emb.injective

private lemma lift_dense_step {m d : ℕ} (G : SimpleGraph (Fin m))
    (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m)
    (P : (Fin m → Fin d → ℝ) → Prop)
    (hP_local : ∀ a b, (∀ u ∈ prefixSet σ k, a u = b u) → (P a ↔ P b))
    (hP_dense : GoodSet G d σ k ⊆ closure {a ∈ GoodSet G d σ k | P a}) :
    GoodSet G d σ (k + 1) ⊆ closure {a ∈ GoodSet G d σ (k + 1) | P a} := by
  let v : Fin m := σ ⟨k, hk⟩
  let N : Finset (Fin m) := nonNbrPerm G σ ⟨k, hk⟩
  obtain ⟨U, hU_open, hGood_eq⟩ := isOpen_goodSet_within_orth G d σ (k + 1)
  intro a₀ ha₀
  have ha₀_k : a₀ ∈ GoodSet G d σ k :=
    ⟨fun u hu v' hv' => ha₀.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hu).2⟩)
        v' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hv').2⟩),
      fun j hj => ha₀.2 j (Nat.lt_succ_of_lt hj)⟩
  let B (b : Fin m → Fin d → ℝ) : Matrix N (Fin d) ℝ := Matrix.of fun j r => b j.1 r
  let G_mat (b : Fin m → Fin d → ℝ) := B b * (B b).transpose
  let proj_v (b : Fin m → Fin d → ℝ) : Fin d → ℝ :=
    a₀ v - ((G_mat b).det)⁻¹ • ((B b).transpose *ᵥ ((G_mat b).adjugate *ᵥ (B b *ᵥ a₀ v)))
  let lift (b : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ := Function.update b v (proj_v b)
  have hG_a₀ : (G_mat a₀).det ≠ 0 := by
    have hli : LinearIndependent ℝ (fun j : N => a₀ j.1) := (ha₀.2 ⟨k, hk⟩ (Nat.lt_succ_self k)).2
    have heq : G_mat a₀ = gramMat N a₀ := by
      ext x y; simp [G_mat, B, gramMat, Matrix.mul_apply, dotProduct]
    rw [heq]
    exact (gramMat_det_ne_zero_iff N a₀).mpr hli
  have hBa₀ : B a₀ *ᵥ a₀ v = 0 := by
    funext j
    obtain ⟨_, hj_lt, hj_na⟩ := Finset.mem_filter.mp j.2
    have hj_mem : j.1 ∈ prefixSet σ (k + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hj_lt⟩
    have hv_mem : v ∈ prefixSet σ (k + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v]⟩
    have hne : j.1 ≠ v := fun h => hj_lt.ne (by rw [h]; simp [v])
    exact ha₀.1 j.1 hj_mem v hv_mem hne hj_na
  have hlift_a₀ : lift a₀ = a₀ := by
    have hp : proj_v a₀ = a₀ v := by
      dsimp only [proj_v]
      rw [hBa₀, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, sub_zero]
    ext w r
    by_cases hwv : w = v
    · subst hwv; simp [lift, hp]
    · simp [lift, hwv]
  have hcont_G : ∀ x y, Continuous fun b : Fin m → Fin d → ℝ => G_mat b x y := fun x y => by
    simp only [G_mat, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    refine continuous_finsetSum _ fun r _ => ?_
    have hx : Continuous fun b : Fin m → Fin d → ℝ => b x.1 r :=
      (continuous_apply r).comp (continuous_apply x.1)
    have hy : Continuous fun b : Fin m → Fin d → ℝ => b y.1 r :=
      (continuous_apply r).comp (continuous_apply y.1)
    exact hx.mul hy
  have hcont_det : Continuous fun b => (G_mat b).det := continuous_matrix_det hcont_G
  have hcont_proj : ContinuousAt proj_v a₀ := by
    rw [continuousAt_pi]; intro r
    refine continuousAt_const.sub ?_
    refine ContinuousAt.mul (hcont_det.continuousAt.inv₀ hG_a₀) ?_
    have hBT_cont : Continuous fun b =>
        ((B b).transpose *ᵥ ((G_mat b).adjugate *ᵥ (B b *ᵥ a₀ v))) r := by
      simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ ?_
      · exact (continuous_apply r).comp (continuous_apply x.1)
      · refine continuous_finsetSum _ fun y _ => Continuous.mul ?_ ?_
        · exact continuous_matrix_adjugate hcont_G x y
        · refine continuous_finsetSum _ fun s _ => ?_
          have hy : Continuous fun b : Fin m → Fin d → ℝ => b y.1 s :=
            (continuous_apply s).comp (continuous_apply y.1)
          exact hy.mul continuous_const
    exact hBT_cont.continuousAt
  have hcont_lift : ContinuousAt lift a₀ := by
    rw [continuousAt_pi]; intro w
    by_cases hwv : w = v
    · subst hwv; simpa [lift] using hcont_proj
    · simpa [lift, hwv] using (continuous_apply w).continuousAt
  rw [mem_closure_iff]
  intro W hW ha₀W
  have hWU_open : IsOpen (W ∩ U ∩ {a | (G_mat a).det ≠ 0}) :=
    (hW.inter hU_open).inter (isOpen_ne.preimage hcont_det)
  have ha₀_mem : a₀ ∈ W ∩ U ∩ {a | (G_mat a).det ≠ 0} := by
    have ha₀U : a₀ ∈ U := ((hGood_eq ▸ ha₀) : a₀ ∈ OrthSet G d (prefixSet σ (k + 1)) ∩ U).2
    exact ⟨⟨ha₀W, ha₀U⟩, hG_a₀⟩
  have hnhds : lift ⁻¹' (W ∩ U ∩ {a | (G_mat a).det ≠ 0}) ∈ nhds a₀ :=
    hcont_lift.preimage_mem_nhds (hWU_open.mem_nhds (by rwa [hlift_a₀]))
  obtain ⟨V, hV_sub, hV_open, ha₀V⟩ := mem_nhds_iff.mp hnhds
  have hcl := hP_dense ha₀_k
  rw [mem_closure_iff] at hcl
  obtain ⟨b, hbV, hb_good, hbP⟩ := hcl V hV_open ha₀V
  have hlb := hV_sub hbV
  have hb_det : (G_mat b).det ≠ 0 := by
    have hdet_lb : (G_mat (lift b)).det ≠ 0 := hlb.2
    have hBeq : B (lift b) = B b := by
      ext j r
      have hj_lt : σ.symm j.1 < ⟨k, hk⟩ := (Finset.mem_filter.mp j.2).2.1
      have hj_ne : j.1 ≠ v := fun h => hj_lt.ne (by rw [h]; simp [v])
      simp [B, lift, Function.update_of_ne hj_ne]
    simpa [G_mat, hBeq] using hdet_lb
  have hlb_orth : lift b ∈ OrthSet G d (prefixSet σ (k + 1)) := by
    have hB_perp : B b *ᵥ proj_v b = 0 := by
      change B b *ᵥ (a₀ v - ((G_mat b).det)⁻¹ •
        ((B b).transpose *ᵥ ((G_mat b).adjugate *ᵥ (B b *ᵥ a₀ v)))) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show B b * (B b).transpose = G_mat b from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate (G_mat b), Matrix.smul_mulVec, Matrix.one_mulVec,
        smul_smul, inv_mul_cancel₀ hb_det, one_smul, sub_self]
    intro u hu w hw huw hna
    have hpre_eq : ∀ x ∈ prefixSet σ k, lift b x = b x := fun x hx => by
      have hx_ne : x ≠ v := fun h => by
        have := (Finset.mem_filter.mp hx).2
        rw [h] at this; simp [v] at this
      simp [lift, Function.update_of_ne hx_ne]
    have hu' : u = v ∨ u ∈ prefixSet σ k := by
      have := (Finset.mem_filter.mp hu).2
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp this) with hlt | heq
      · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
      · exact .inl (σ.symm.injective (Fin.ext (by simp [v, heq])))
    have hw' : w = v ∨ w ∈ prefixSet σ k := by
      have := (Finset.mem_filter.mp hw).2
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp this) with hlt | heq
      · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩)
      · exact .inl (σ.symm.injective (Fin.ext (by simp [v, heq])))
    rcases hu' with rfl | hu_k <;> rcases hw' with rfl | hw_k
    · exact absurd rfl huw
    · have hw_mem : w ∈ N := Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw_k).2, mt G.adj_symm hna⟩
      have h0 := congrFun hB_perp ⟨w, hw_mem⟩
      rw [dotProduct_comm, hpre_eq w hw_k]
      simpa [lift, B, Matrix.mulVec, dotProduct] using h0
    · have hu_mem : u ∈ N := Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu_k).2, hna⟩
      have h0 := congrFun hB_perp ⟨u, hu_mem⟩
      rw [hpre_eq u hu_k]
      simpa [lift, B, Matrix.mulVec, dotProduct] using h0
    · rw [hpre_eq u hu_k, hpre_eq w hw_k]
      exact hb_good.1 u hu_k w hw_k huw hna
  have hlb_good : lift b ∈ GoodSet G d σ (k + 1) := by
    rw [hGood_eq]
    exact ⟨hlb_orth, hlb.1.2⟩
  have hlb_P : P (lift b) := by
    refine (hP_local (lift b) b fun u hu => ?_).mpr hbP
    have hu_ne : u ≠ v := fun h => by
      have := (Finset.mem_filter.mp hu).2
      rw [h] at this; simp [v] at this
    simp [lift, Function.update_of_ne hu_ne]
  exact ⟨lift b, hlb.1.1, hlb_good, hlb_P⟩

/-! ### 4. Main Outer & Inner Induction for Lovász–Saks–Schrijver -/

private lemma swap_conj_5 {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    simp only [Equiv.swap_apply_def, hab, hac, hab.symm, hac.symm, hbc.symm, ↓reduceIte]
  · by_cases hxb : x = b
    · subst hxb
      simp only [Equiv.swap_apply_def, hab, hac, hab.symm, hac.symm, hbc.symm, ↓reduceIte]
    · by_cases hxc : x = c
      · subst hxc
        simp only [Equiv.swap_apply_def, hab, hac, hab.symm, hac.symm, hbc.symm, ↓reduceIte]
      · simp only [Equiv.swap_apply_def, hxa, hxb, hxc, ↓reduceIte]

private lemma prefixSet_mul_swap {m : ℕ} (ρ : Equiv.Perm (Fin m)) (a b : Fin m)
    {n : ℕ} (ha : a.1 < n) (hb : b.1 < n) :
    prefixSet (ρ * Equiv.swap a b) n = prefixSet ρ n := by
  ext z
  have hsymm : (ρ * Equiv.swap a b).symm z = Equiv.swap a b (ρ.symm z) := by
    rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, hsymm]
  by_cases h1 : ρ.symm z = a
  · rw [h1, Equiv.swap_apply_left]; exact ⟨fun _ => ha, fun _ => hb⟩
  · by_cases h2 : ρ.symm z = b
    · rw [h2, Equiv.swap_apply_right]; exact ⟨fun _ => hb, fun _ => ha⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma goodSet_swap_adj_eq {m d : ℕ} (G : SimpleGraph (Fin m))
    {i : ℕ} (hi0 : 1 ≤ i) (him : i < m)
    (σ : Equiv.Perm (Fin m)) (hadj : G.Adj (σ ⟨i - 1, by omega⟩) (σ ⟨i, him⟩)) :
    GoodSet G d σ (i + 1) = GoodSet G d (σ * Equiv.swap ⟨i - 1, by omega⟩ ⟨i, him⟩) (i + 1) := by
  let p1 : Fin m := ⟨i - 1, by omega⟩
  let p2 : Fin m := ⟨i, him⟩
  let τ := σ * Equiv.swap p1 p2
  have h12_ne : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
  have hpref_eq : prefixSet σ (i + 1) = prefixSet τ (i + 1) :=
    (prefixSet_mul_swap σ p1 p2 (by dsimp [p1]; omega) (by dsimp [p2]; omega)).symm
  have h_sub : ∀ (ρ₁ ρ₂ : Equiv.Perm (Fin m)), ρ₂ = ρ₁ * Equiv.swap p1 p2 →
      G.Adj (ρ₁ p1) (ρ₁ p2) →
      ∀ (a : Fin m → Fin d → ℝ),
      (∀ k : Fin m, k.1 < i + 1 → a (ρ₁ k) ≠ 0 ∧ LinearIndependent ℝ (fun j : nonNbrPerm G ρ₁ k => a j.1)) →
      ∀ k : Fin m, k.1 < i + 1 → a (ρ₂ k) ≠ 0 ∧ LinearIndependent ℝ (fun j : nonNbrPerm G ρ₂ k => a j.1) := by
    intro ρ₁ ρ₂ hρ₂ hρ₁adj a h k hk
    have hρ₂_symm : ∀ j : Fin m, ρ₂.symm j = Equiv.swap p1 p2 (ρ₁.symm j) := fun j => by
      rw [hρ₂, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have hk_pair : ∃ k' : Fin m, k'.1 < i + 1 ∧ ρ₂ k = ρ₁ k' ∧ nonNbrPerm G ρ₂ k = nonNbrPerm G ρ₁ k' := by
      by_cases hk1 : k = p1
      · refine ⟨p2, Nat.lt_succ_self i, by rw [hρ₂, Equiv.Perm.mul_apply, hk1, Equiv.swap_apply_left], ?_⟩
        ext j
        simp only [nonNbrPerm, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hρ₂_symm j, hρ₂, Equiv.Perm.mul_apply, hk1, Equiv.swap_apply_left]
        by_cases hj1 : ρ₁.symm j = p1
        · have hj1' : j = ρ₁ p1 := ρ₁.symm.injective (by simpa using hj1)
          subst hj1'
          rw [hj1, Equiv.swap_apply_left]
          simp [p1, p2, hρ₁adj]
        · by_cases hj2 : ρ₁.symm j = p2
          · rw [hj2, Equiv.swap_apply_right]
            simp [p1, p2]
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
            have hj_ne1 : (ρ₁.symm j).1 ≠ i - 1 := fun hq => hj1 (Fin.ext hq)
            simp only [Fin.lt_def, p1, p2]
            constructor <;> intro ⟨hlt, hna⟩ <;> exact ⟨by omega, hna⟩
      · by_cases hk2 : k = p2
        · refine ⟨p1, by simp only [p1]; omega, by rw [hρ₂, Equiv.Perm.mul_apply, hk2, Equiv.swap_apply_right], ?_⟩
          ext j
          simp only [nonNbrPerm, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hρ₂_symm j, hρ₂, Equiv.Perm.mul_apply, hk2, Equiv.swap_apply_right]
          by_cases hj1 : ρ₁.symm j = p1
          · rw [hj1, Equiv.swap_apply_left]
            simp [p1, p2]
          · by_cases hj2 : ρ₁.symm j = p2
            · have hj2' : j = ρ₁ p2 := ρ₁.symm.injective (by simpa using hj2)
              subst hj2'
              rw [hj2, Equiv.swap_apply_right]
              simp [p1, p2, G.adj_symm hρ₁adj]
            · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
              have hj_ne1 : (ρ₁.symm j).1 ≠ i - 1 := fun hq => hj1 (Fin.ext hq)
              have hj_ne2 : (ρ₁.symm j).1 ≠ i := fun hq => hj2 (Fin.ext hq)
              change ((ρ₁.symm j).1 < i ∧ ¬ G.Adj j (ρ₁ p1)) ↔
                ((ρ₁.symm j).1 < i - 1 ∧ ¬ G.Adj j (ρ₁ p1))
              constructor <;> intro ⟨hlt, hna⟩ <;> exact ⟨by omega, hna⟩
        · refine ⟨k, hk, by rw [hρ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk1 hk2], ?_⟩
          ext j
          have hk_lt : k.1 < i - 1 := by
            have h1 : k.1 ≠ i - 1 := fun hq => hk1 (Fin.ext hq)
            have h2 : k.1 ≠ i := fun hq => hk2 (Fin.ext hq)
            omega
          simp only [nonNbrPerm, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hρ₂_symm j, hρ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          by_cases hj1 : ρ₁.symm j = p1
          · rw [hj1, Equiv.swap_apply_left]
            simp only [Fin.lt_def, p1, p2]; constructor <;> intro ⟨hlt, _⟩ <;> omega
          · by_cases hj2 : ρ₁.symm j = p2
            · rw [hj2, Equiv.swap_apply_right]
              simp only [Fin.lt_def, p1, p2]; constructor <;> intro ⟨hlt, _⟩ <;> omega
            · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    obtain ⟨k', hk', hρeq, hnbr⟩ := hk_pair
    rw [hρeq, hnbr]
    exact h k' hk'
  have hσ_eq : σ = τ * Equiv.swap p1 p2 := by
    dsimp [τ]; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hτadj : G.Adj (τ p1) (τ p2) := by
    dsimp [τ]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact G.adj_symm hadj
  ext a
  simp only [GoodSet, Set.mem_ofPred_eq, hpref_eq]
  exact and_congr_right fun _ =>
    ⟨h_sub σ τ rfl hadj a, h_sub τ σ hσ_eq hτadj a⟩

private lemma ats_swap_last {m d : ℕ} (G : SimpleGraph (Fin m))
    (hd1 : 1 ≤ d) (hdm : d ≤ m) (hconn : IsVertexConnected G (m - d))
    {i : ℕ} (hdi : d ≤ i) (him : i < m)
    (hIH_i : ∀ (σ τ : Equiv.Perm (Fin m)), prefixSet σ i = prefixSet τ i →
      ATSRel (GoodSet G d σ i) (GoodSet G d τ i)) :
    ∀ (σ : Equiv.Perm (Fin m)),
      ATSRel (GoodSet G d σ (i + 1))
        (GoodSet G d (σ * Equiv.swap ⟨i - 1, by omega⟩ ⟨i, him⟩) (i + 1)) := by
  have hagree_i : ∀ (σ₁ σ₂ : Equiv.Perm (Fin m)),
      prefixSet σ₁ (i + 1) = prefixSet σ₂ (i + 1) →
      σ₁ ⟨i, him⟩ = σ₂ ⟨i, him⟩ →
      ATSRel (GoodSet G d σ₁ (i + 1)) (GoodSet G d σ₂ (i + 1)) := by
    intro σ₁ σ₂ hpref hlast
    have hpref_i : prefixSet σ₁ i = prefixSet σ₂ i := by
      ext x
      have hx1 : x ∈ prefixSet σ₁ (i + 1) ↔ x ∈ prefixSet σ₂ (i + 1) := by rw [hpref]
      simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 ⊢
      have hne : x = σ₁ ⟨i, him⟩ ↔ x = σ₂ ⟨i, him⟩ := by rw [hlast]
      constructor
      · intro hlt
        have hlt2 : (σ₂.symm x).1 < i + 1 := hx1.mp (Nat.lt_succ_of_lt hlt)
        have hxne : x ≠ σ₂ ⟨i, him⟩ := hne.not.mp fun heq => by
          have := congrArg (fun z => (σ₁.symm z).1) heq
          simp at this; omega
        have hne2 : (σ₂.symm x).1 ≠ i := fun heq => hxne (σ₂.symm.injective (Fin.ext (by simpa using heq)))
        omega
      · intro hlt
        have hlt1 : (σ₁.symm x).1 < i + 1 := hx1.mpr (Nat.lt_succ_of_lt hlt)
        have hxne : x ≠ σ₁ ⟨i, him⟩ := hne.not.mpr fun heq => by
          have := congrArg (fun z => (σ₂.symm z).1) heq
          simp at this; omega
        have hne1 : (σ₁.symm x).1 ≠ i := fun heq => hxne (σ₁.symm.injective (Fin.ext (by simpa using heq)))
        omega
    have hsub : ∀ ρ₁ ρ₂ : Equiv.Perm (Fin m),
        prefixSet ρ₁ (i + 1) = prefixSet ρ₂ (i + 1) →
        ρ₁ ⟨i, him⟩ = ρ₂ ⟨i, him⟩ →
        prefixSet ρ₁ i = prefixSet ρ₂ i →
        GoodSet G d ρ₁ (i + 1) ⊆ closure (GoodSet G d ρ₁ (i + 1) ∩ GoodSet G d ρ₂ (i + 1)) := by
      intro ρ₁ ρ₂ hpr hlst hpri
      have hdense12 : GoodSet G d ρ₁ i ⊆ closure {a ∈ GoodSet G d ρ₁ i | a ∈ GoodSet G d ρ₂ i} :=
        (hIH_i ρ₁ ρ₂ hpri).1
      have hP_local : ∀ a b, (∀ u ∈ prefixSet ρ₁ i, a u = b u) →
          (a ∈ GoodSet G d ρ₂ i ↔ b ∈ GoodSet G d ρ₂ i) := by
        have hloc : ∀ x y, (∀ u ∈ prefixSet ρ₁ i, x u = y u) →
            x ∈ GoodSet G d ρ₂ i → y ∈ GoodSet G d ρ₂ i := by
          intro x y hxy hx
          refine ⟨fun u hu v hv huv hna => ?_, fun k hk => ?_⟩
          · rw [← hxy u (hpri ▸ hu), ← hxy v (hpri ▸ hv)]
            exact hx.1 u hu v hv huv hna
          · have hk_mem : ρ₂ k ∈ prefixSet ρ₁ i :=
              hpri ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩
            rw [← hxy (ρ₂ k) hk_mem]
            refine ⟨(hx.2 k hk).1, ?_⟩
            have hfn_eq : (fun j : nonNbrPerm G ρ₂ k => y j.1) =
                fun j : nonNbrPerm G ρ₂ k => x j.1 := by
              funext j
              have hj_mem : j.1 ∈ prefixSet ρ₁ i := hpri ▸
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp j.2).2.1 hk⟩
              exact (hxy j.1 hj_mem).symm
            rw [hfn_eq]; exact (hx.2 k hk).2
        intro a b hab; exact ⟨hloc a b hab, hloc b a fun u hu => (hab u hu).symm⟩
      have hlift := lift_dense_step G ρ₁ him (fun a => a ∈ GoodSet G d ρ₂ i) hP_local hdense12
      refine hlift.trans (closure_mono ?_)
      rintro a ⟨ha₁, ha₂⟩
      refine ⟨ha₁, hpr ▸ ha₁.1, fun k hk => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
      · exact ha₂.2 k hlt
      · have hkeq : k = ⟨i, him⟩ := Fin.ext heq
        subst hkeq
        rw [← hlst]
        have hnbr_eq : nonNbrPerm G ρ₂ ⟨i, him⟩ = nonNbrPerm G ρ₁ ⟨i, him⟩ := by
          ext j
          simp only [nonNbrPerm, Finset.mem_filter, Finset.mem_univ, true_and, hlst]
          have hmem : j ∈ prefixSet ρ₁ i ↔ j ∈ prefixSet ρ₂ i := by rw [hpri]
          simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have h1 : ρ₁.symm j < ⟨i, him⟩ ↔ (ρ₁.symm j).1 < i := Iff.rfl
          have h2 : ρ₂.symm j < ⟨i, him⟩ ↔ (ρ₂.symm j).1 < i := Iff.rfl
          rw [h1, h2, hmem]
        have h1 := ha₁.2 ⟨i, him⟩ (Nat.lt_succ_self i)
        refine ⟨h1.1, ?_⟩
        rw [hnbr_eq]; exact h1.2
    exact ⟨hsub σ₁ σ₂ hpref hlast hpref_i,
      by rw [Set.inter_comm]; exact hsub σ₂ σ₁ hpref.symm hlast.symm hpref_i.symm⟩
  have hadj_swap : ∀ (σ : Equiv.Perm (Fin m)),
      G.Adj (σ ⟨i - 1, by omega⟩) (σ ⟨i, him⟩) →
      ATSRel (GoodSet G d σ (i + 1))
        (GoodSet G d (σ * Equiv.swap ⟨i - 1, by omega⟩ ⟨i, him⟩) (i + 1)) := by
    intro σ hadj
    rw [← goodSet_swap_adj_eq G (by omega : 1 ≤ i) him σ hadj]
    exact ⟨subset_closure.trans (closure_mono fun _ h => ⟨h, h⟩),
      subset_closure.trans (closure_mono fun _ h => ⟨h, h⟩)⟩
  have hwalk_len : ∀ len : ℕ, ∀ (σ : Equiv.Perm (Fin m))
      (u₀ v₀ : (prefixSet σ (i + 1) : Set (Fin m)))
      (hu₀ : u₀.1 = σ ⟨i - 1, by omega⟩) (hv₀ : v₀.1 = σ ⟨i, him⟩)
      (w : (G.induce (prefixSet σ (i + 1) : Set (Fin m))).Walk u₀ v₀),
      w.length ≤ len →
      ATSRel (GoodSet G d σ (i + 1))
        (GoodSet G d (σ * Equiv.swap ⟨i - 1, by omega⟩ ⟨i, him⟩) (i + 1)) := by
    intro len
    induction len with
    | zero =>
      intro σ u₀ v₀ hu₀ hv₀ w hlen
      cases w with
      | nil =>
        have heq : (⟨i - 1, by omega⟩ : Fin m) = ⟨i, him⟩ := σ.injective (hu₀.symm.trans hv₀)
        have : i - 1 = i := congrArg Fin.val heq
        omega
      | cons _ _ => simp at hlen
    | succ len ih =>
      intro σ u₀ v₀ hu₀ hv₀ w hlen
      cases w with
      | nil =>
        have heq : (⟨i - 1, by omega⟩ : Fin m) = ⟨i, him⟩ := σ.injective (hu₀.symm.trans hv₀)
        have : i - 1 = i := congrArg Fin.val heq
        omega
      | @cons _ x _ hadj w' =>
        have hadj_G : G.Adj (σ ⟨i - 1, by omega⟩) x.1 := hu₀ ▸ hadj
        by_cases hxv : x.1 = σ ⟨i, him⟩
        · have hadj' : G.Adj (σ ⟨i - 1, by omega⟩) (σ ⟨i, him⟩) := by
            rw [← hxv]; exact hadj_G
          exact hadj_swap σ hadj'
        · have hxu : x.1 ≠ σ ⟨i - 1, by omega⟩ := fun h =>
            G.loopless.irrefl (σ ⟨i - 1, by omega⟩) (by rw [h] at hadj_G; exact hadj_G)
          let p1 : Fin m := ⟨i - 1, by omega⟩
          let p2 : Fin m := ⟨i, him⟩
          let px : Fin m := σ.symm x.1
          have hpx_lt : px.1 < i - 1 := by
            have hx_mem : (σ.symm x.1).1 < i + 1 := (Finset.mem_filter.mp x.2).2
            have hne1 : px ≠ p1 := fun h => hxu (by rw [← σ.apply_symm_apply x.1]; exact congrArg σ h)
            have hne2 : px ≠ p2 := fun h => hxv (by rw [← σ.apply_symm_apply x.1]; exact congrArg σ h)
            have hne1' : px.1 ≠ i - 1 := fun h => hne1 (Fin.ext h)
            have hne2' : px.1 ≠ i := fun h => hne2 (Fin.ext h)
            omega
          let σ₁ := σ * Equiv.swap px p1
          let σ₂ := σ₁ * Equiv.swap p1 p2
          let σ₃ := σ₂ * Equiv.swap px p1
          let σ₄ := σ₃ * Equiv.swap p1 p2
          let σ₅ := σ₄ * Equiv.swap px p1
          have h12_ne : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
          have hpx2_ne : px ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p2] at this; omega
          have hpx1_ne : px ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p1] at this; omega
          have hτ_eq : σ₅ = σ * Equiv.swap p1 p2 := by
            have h5 := swap_conj_5 hpx1_ne hpx2_ne h12_ne
            dsimp only [σ₅, σ₄, σ₃, σ₂, σ₁]
            simp only [mul_assoc] at h5 ⊢
            rw [h5]
          have hS : ∀ (ρ : Equiv.Perm (Fin m)), prefixSet ρ (i + 1) = prefixSet σ (i + 1) →
              ∃ U, IsOpen U ∧ GoodSet G d ρ (i + 1) = OrthSet G d (prefixSet σ (i + 1)) ∩ U := by
            intro ρ hpr
            obtain ⟨U, hU, hG⟩ := isOpen_goodSet_within_orth G d ρ (i + 1)
            exact ⟨U, hU, by rw [hG, hpr]⟩
          have hp1_lt : p1.1 < i + 1 := by dsimp [p1]; omega
          have hp2_lt : p2.1 < i + 1 := by dsimp [p2]; omega
          have hpx_lt' : px.1 < i + 1 := by omega
          have hpr1 : prefixSet σ₁ (i + 1) = prefixSet σ (i + 1) :=
            prefixSet_mul_swap σ px p1 hpx_lt' hp1_lt
          have hpr2 : prefixSet σ₂ (i + 1) = prefixSet σ (i + 1) :=
            (prefixSet_mul_swap σ₁ p1 p2 hp1_lt hp2_lt).trans hpr1
          have hpr3 : prefixSet σ₃ (i + 1) = prefixSet σ (i + 1) :=
            (prefixSet_mul_swap σ₂ px p1 hpx_lt' hp1_lt).trans hpr2
          have hpr4 : prefixSet σ₄ (i + 1) = prefixSet σ (i + 1) :=
            (prefixSet_mul_swap σ₃ p1 p2 hp1_lt hp2_lt).trans hpr3
          have hpr5 : prefixSet σ₅ (i + 1) = prefixSet σ (i + 1) :=
            (prefixSet_mul_swap σ₄ px p1 hpx_lt' hp1_lt).trans hpr4
          have step1 : ATSRel (GoodSet G d σ (i + 1)) (GoodSet G d σ₁ (i + 1)) :=
            hagree_i σ σ₁ hpr1.symm (by
              change σ p2 = (σ * Equiv.swap px p1) p2
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpx2_ne.symm h12_ne.symm])
          have step2 : ATSRel (GoodSet G d σ₁ (i + 1)) (GoodSet G d σ₂ (i + 1)) := by
            have hσ₁p1 : σ₁ p1 = x.1 := by
              change (σ * Equiv.swap px p1) p1 = x.1
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact σ.apply_symm_apply x.1
            have hσ₁p2 : σ₁ p2 = σ p2 := by
              change (σ * Equiv.swap px p1) p2 = σ p2
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpx2_ne.symm h12_ne.symm]
            have hx_mem1 : σ₁ p1 ∈ prefixSet σ₁ (i + 1) := by rw [hpr1, hσ₁p1]; exact x.2
            have hv_mem1 : σ₁ p2 ∈ prefixSet σ₁ (i + 1) := by rw [hpr1, hσ₁p2, ← hv₀]; exact v₀.2
            let f_hom : (G.induce (prefixSet σ (i + 1) : Set (Fin m))) →g
                (G.induce (prefixSet σ₁ (i + 1) : Set (Fin m))) :=
              ⟨fun z => ⟨z.1, hpr1.symm ▸ z.2⟩, fun h => h⟩
            let w''' : (G.induce (prefixSet σ₁ (i + 1) : Set (Fin m))).Walk ⟨σ₁ p1, hx_mem1⟩ ⟨σ₁ p2, hv_mem1⟩ :=
              (w'.map f_hom).copy (Subtype.ext hσ₁p1.symm)
                (Subtype.ext (show v₀.1 = σ₁ p2 by rw [hv₀, ← hσ₁p2]))
            have hlen' : w'''.length ≤ len := by
              dsimp only [w''']
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
              have : (SimpleGraph.Walk.cons hadj w').length = w'.length + 1 := rfl
              omega
            exact ih σ₁ ⟨σ₁ p1, hx_mem1⟩ ⟨σ₁ p2, hv_mem1⟩ rfl rfl w''' hlen'
          have step3 : ATSRel (GoodSet G d σ₂ (i + 1)) (GoodSet G d σ₃ (i + 1)) := by
            have h3 : σ₂ p2 = σ₃ p2 := by
              dsimp only [σ₃]
              conv_rhs => rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpx2_ne.symm h12_ne.symm]
            exact hagree_i σ₂ σ₃ (hpr2.trans hpr3.symm) h3
          have step4 : ATSRel (GoodSet G d σ₃ (i + 1)) (GoodSet G d σ₄ (i + 1)) := by
            have hσ₃_adj : G.Adj (σ₃ p1) (σ₃ p2) := by
              have h3p1 : σ₃ p1 = σ p1 := by
                change (σ * Equiv.swap px p1 * Equiv.swap p1 p2 * Equiv.swap px p1) p1 = σ p1
                rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpx1_ne hpx2_ne,
                  Equiv.swap_apply_left]
              have h3p2 : σ₃ p2 = x.1 := by
                change (σ * Equiv.swap px p1 * Equiv.swap p1 p2 * Equiv.swap px p1) p2 = x.1
                rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hpx2_ne.symm h12_ne.symm,
                  Equiv.swap_apply_right, Equiv.swap_apply_right]
                exact σ.apply_symm_apply x.1
              rw [h3p1, h3p2]
              exact hadj_G
            exact hadj_swap σ₃ hσ₃_adj
          have step5 : ATSRel (GoodSet G d σ₄ (i + 1)) (GoodSet G d σ₅ (i + 1)) := by
            have h5 : σ₄ p2 = σ₅ p2 := by
              dsimp only [σ₅]
              conv_rhs => rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpx2_ne.symm h12_ne.symm]
            exact hagree_i σ₄ σ₅ (hpr4.trans hpr5.symm) h5
          have t12 := atsRel_trans_open (hS σ rfl) (hS σ₁ hpr1) (hS σ₂ hpr2) step1 step2
          have t13 := atsRel_trans_open (hS σ rfl) (hS σ₂ hpr2) (hS σ₃ hpr3) t12 step3
          have t14 := atsRel_trans_open (hS σ rfl) (hS σ₃ hpr3) (hS σ₄ hpr4) t13 step4
          have t15 := atsRel_trans_open (hS σ rfl) (hS σ₄ hpr4) (hS σ₅ hpr5) t14 step5
          rwa [hτ_eq] at t15
  intro σ
  let S := prefixSet σ (i + 1)
  have hS_card : S.card = i + 1 := prefixSet_card σ (by omega)
  let compS := Finset.univ \ S
  have hcomp_card : compS.card < m - d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin, hS_card]
    omega
  have hconnS := hconn.2 compS hcomp_card
  have hcomp_compl : (compS : Set (Fin m))ᶜ = (S : Set (Fin m)) := by
    ext z; simp [compS]
  have hconnS' : (G.induce (S : Set (Fin m))).Preconnected := by
    rwa [hcomp_compl] at hconnS
  have hu : σ ⟨i - 1, by omega⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hv : σ ⟨i, him⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  obtain ⟨w⟩ := hconnS' ⟨σ ⟨i - 1, by omega⟩, hu⟩ ⟨σ ⟨i, him⟩, hv⟩
  exact hwalk_len w.length σ ⟨σ ⟨i - 1, by omega⟩, hu⟩ ⟨σ ⟨i, him⟩, hv⟩ rfl rfl w le_rfl

private lemma lovasz_saks_schrijver_orthogonal_rep {m d : ℕ} (G : SimpleGraph (Fin m))
    (hd1 : 1 ≤ d) (hdm : d ≤ m) (hconn : IsVertexConnected G (m - d)) :
    ∃ a : Fin m → Fin d → ℝ, IsGeneralPositionOrthogonalRep G ℝ a := by
  have hmain : ∀ i : ℕ, d ≤ i → i ≤ m →
      (∀ σ : Equiv.Perm (Fin m), (GPSet G d (prefixSet σ i)).Nonempty ∧
        GoodSet G d σ i ⊆ closure (GPSet G d (prefixSet σ i))) ∧
      (∀ σ τ : Equiv.Perm (Fin m), prefixSet σ i = prefixSet τ i →
        ATSRel (GoodSet G d σ i) (GoodSet G d τ i)) := by
    intro i hdi him
    induction i, hdi using Nat.le_induction with
    | base =>
      refine ⟨fun σ => goodSet_base_d G hd1 hdm hconn σ, fun σ τ hpref => ?_⟩
      have hdσ := (goodSet_base_d G hd1 hdm hconn σ).2
      have hdτ := (goodSet_base_d G hd1 hdm hconn τ).2
      have hsub1 : GPSet G d (prefixSet σ d) ⊆ GoodSet G d σ d ∩ GoodSet G d τ d := fun a ha =>
        ⟨gpSet_subset_goodSet G hd1 hdm hconn σ d ha,
          gpSet_subset_goodSet G hd1 hdm hconn τ d (hpref ▸ ha)⟩
      refine ⟨hdσ.trans (closure_mono hsub1), ?_⟩
      rw [← hpref] at hdτ
      exact hdτ.trans (closure_mono hsub1)
    | @succ i hdi ih =>
      have ih' := ih (Nat.le_of_succ_le him)
      have him_lt : i < m := him
      have hIH_gp := ih'.1
      have hIH_ats := ih'.2
      have hats_agree : ∀ (σ₁ σ₂ : Equiv.Perm (Fin m)),
          prefixSet σ₁ (i + 1) = prefixSet σ₂ (i + 1) →
          σ₁ ⟨i, him_lt⟩ = σ₂ ⟨i, him_lt⟩ →
          ATSRel (GoodSet G d σ₁ (i + 1)) (GoodSet G d σ₂ (i + 1)) := by
        intro σ₁ σ₂ hpref hlast
        have hpref_i : prefixSet σ₁ i = prefixSet σ₂ i := by
          ext x
          have hx1 : x ∈ prefixSet σ₁ (i + 1) ↔ x ∈ prefixSet σ₂ (i + 1) := by rw [hpref]
          simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 ⊢
          have hne : x = σ₁ ⟨i, him_lt⟩ ↔ x = σ₂ ⟨i, him_lt⟩ := by rw [hlast]
          constructor
          · intro hlt
            have hlt2 : (σ₂.symm x).1 < i + 1 := hx1.mp (Nat.lt_succ_of_lt hlt)
            have hxne : x ≠ σ₂ ⟨i, him_lt⟩ := hne.not.mp fun heq => by
              have := congrArg (fun z => (σ₁.symm z).1) heq
              simp at this; omega
            have hne2 : (σ₂.symm x).1 ≠ i := fun heq => hxne (σ₂.symm.injective (Fin.ext (by simpa using heq)))
            omega
          · intro hlt
            have hlt1 : (σ₁.symm x).1 < i + 1 := hx1.mpr (Nat.lt_succ_of_lt hlt)
            have hxne : x ≠ σ₁ ⟨i, him_lt⟩ := hne.not.mpr fun heq => by
              have := congrArg (fun z => (σ₂.symm z).1) heq
              simp at this; omega
            have hne1 : (σ₁.symm x).1 ≠ i := fun heq => hxne (σ₁.symm.injective (Fin.ext (by simpa using heq)))
            omega
        have hsub : ∀ ρ₁ ρ₂ : Equiv.Perm (Fin m),
            prefixSet ρ₁ (i + 1) = prefixSet ρ₂ (i + 1) →
            ρ₁ ⟨i, him_lt⟩ = ρ₂ ⟨i, him_lt⟩ →
            prefixSet ρ₁ i = prefixSet ρ₂ i →
            GoodSet G d ρ₁ (i + 1) ⊆ closure (GoodSet G d ρ₁ (i + 1) ∩ GoodSet G d ρ₂ (i + 1)) := by
          intro ρ₁ ρ₂ hpr hlst hpri
          have hdense12 : GoodSet G d ρ₁ i ⊆ closure {a ∈ GoodSet G d ρ₁ i | a ∈ GoodSet G d ρ₂ i} :=
            (hIH_ats ρ₁ ρ₂ hpri).1
          have hP_local : ∀ a b, (∀ u ∈ prefixSet ρ₁ i, a u = b u) →
              (a ∈ GoodSet G d ρ₂ i ↔ b ∈ GoodSet G d ρ₂ i) := by
            have hloc : ∀ x y, (∀ u ∈ prefixSet ρ₁ i, x u = y u) →
                x ∈ GoodSet G d ρ₂ i → y ∈ GoodSet G d ρ₂ i := by
              intro x y hxy hx
              refine ⟨fun u hu v hv huv hna => ?_, fun k hk => ?_⟩
              · rw [← hxy u (hpri ▸ hu), ← hxy v (hpri ▸ hv)]
                exact hx.1 u hu v hv huv hna
              · have hk_mem : ρ₂ k ∈ prefixSet ρ₁ i :=
                  hpri ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩
                rw [← hxy (ρ₂ k) hk_mem]
                refine ⟨(hx.2 k hk).1, ?_⟩
                have hfn_eq : (fun j : nonNbrPerm G ρ₂ k => y j.1) =
                    fun j : nonNbrPerm G ρ₂ k => x j.1 := by
                  funext j
                  have hj_mem : j.1 ∈ prefixSet ρ₁ i := hpri ▸
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp j.2).2.1 hk⟩
                  exact (hxy j.1 hj_mem).symm
                rw [hfn_eq]; exact (hx.2 k hk).2
            intro a b hab; exact ⟨hloc a b hab, hloc b a fun u hu => (hab u hu).symm⟩
          have hlift := lift_dense_step G ρ₁ him_lt (fun a => a ∈ GoodSet G d ρ₂ i) hP_local hdense12
          refine hlift.trans (closure_mono ?_)
          rintro a ⟨ha₁, ha₂⟩
          refine ⟨ha₁, hpr ▸ ha₁.1, fun k hk => ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
          · exact ha₂.2 k hlt
          · have hkeq : k = ⟨i, him_lt⟩ := Fin.ext heq
            subst hkeq
            rw [← hlst]
            have hnbr_eq : nonNbrPerm G ρ₂ ⟨i, him_lt⟩ = nonNbrPerm G ρ₁ ⟨i, him_lt⟩ := by
              ext j
              simp only [nonNbrPerm, Finset.mem_filter, Finset.mem_univ, true_and, hlst]
              have hmem : j ∈ prefixSet ρ₁ i ↔ j ∈ prefixSet ρ₂ i := by rw [hpri]
              simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              have h1 : ρ₁.symm j < ⟨i, him_lt⟩ ↔ (ρ₁.symm j).1 < i := Iff.rfl
              have h2 : ρ₂.symm j < ⟨i, him_lt⟩ ↔ (ρ₂.symm j).1 < i := Iff.rfl
              rw [h1, h2, hmem]
            have h1 := ha₁.2 ⟨i, him_lt⟩ (Nat.lt_succ_self i)
            refine ⟨h1.1, ?_⟩
            rw [hnbr_eq]; exact h1.2
        exact ⟨hsub σ₁ σ₂ hpref hlast hpref_i,
          by rw [Set.inter_comm]; exact hsub σ₂ σ₁ hpref.symm hlast.symm hpref_i.symm⟩
      have hats_all : ∀ σ τ : Equiv.Perm (Fin m), prefixSet σ (i + 1) = prefixSet τ (i + 1) →
          ATSRel (GoodSet G d σ (i + 1)) (GoodSet G d τ (i + 1)) := by
        intro σ τ hpref
        by_cases hlast : σ ⟨i, him_lt⟩ = τ ⟨i, him_lt⟩
        · exact hats_agree σ τ hpref hlast
        · let v := τ ⟨i, him_lt⟩
          have hv_mem : v ∈ prefixSet σ (i + 1) := by
            rw [hpref]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v]⟩
          let q : Fin m := σ.symm v
          have hq_lt : q.1 < i := by
            have hq_le : q.1 < i + 1 := (Finset.mem_filter.mp hv_mem).2
            have hq_ne : q ≠ ⟨i, him_lt⟩ := fun h => hlast (by
              have := congrArg σ h; simpa [q, v] using this.symm)
            have hq_ne' : q.1 ≠ i := fun h => hq_ne (Fin.ext h)
            omega
          let p1 : Fin m := ⟨i - 1, by omega⟩
          let p2 : Fin m := ⟨i, him_lt⟩
          let σ₁ := σ * Equiv.swap q p1
          let σ₂ := σ₁ * Equiv.swap p1 p2
          have hpr1 : prefixSet σ₁ (i + 1) = prefixSet σ (i + 1) :=
            prefixSet_mul_swap σ q p1 (by omega) (by dsimp [p1]; omega)
          have hpr2 : prefixSet σ₂ (i + 1) = prefixSet σ (i + 1) :=
            (prefixSet_mul_swap σ₁ p1 p2 (by dsimp [p1]; omega) (by dsimp [p2]; omega)).trans hpr1
          have hq_ne2 : q ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p2] at this; omega
          have hp12_ne : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
          have step1 : ATSRel (GoodSet G d σ (i + 1)) (GoodSet G d σ₁ (i + 1)) :=
            hats_agree σ σ₁ hpr1.symm (by
              change σ p2 = (σ * Equiv.swap q p1) p2
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hq_ne2.symm hp12_ne.symm])
          have step2 : ATSRel (GoodSet G d σ₁ (i + 1)) (GoodSet G d σ₂ (i + 1)) :=
            ats_swap_last G hd1 hdm hconn hdi him_lt hIH_ats σ₁
          have step3 : ATSRel (GoodSet G d σ₂ (i + 1)) (GoodSet G d τ (i + 1)) := by
            have hlast2 : σ₂ p2 = τ p2 := by
              simp [σ₂, σ₁, p2, Equiv.swap_apply_right, q, v]
            exact hats_agree σ₂ τ (hpr2.trans hpref) hlast2
          have hS : ∀ (ρ : Equiv.Perm (Fin m)), prefixSet ρ (i + 1) = prefixSet σ (i + 1) →
              ∃ U, IsOpen U ∧ GoodSet G d ρ (i + 1) = OrthSet G d (prefixSet σ (i + 1)) ∩ U := by
            intro ρ hpr
            obtain ⟨U, hU, hG⟩ := isOpen_goodSet_within_orth G d ρ (i + 1)
            exact ⟨U, hU, by rw [hG, hpr]⟩
          have t12 := atsRel_trans_open (hS σ rfl) (hS σ₁ hpr1) (hS σ₂ hpr2) step1 step2
          exact atsRel_trans_open (hS σ rfl) (hS σ₂ hpr2) (hS τ hpref.symm) t12 step3
      have hgood_extend : ∀ σ : Equiv.Perm (Fin m), (GoodSet G d σ (i + 1)).Nonempty := by
        intro σ
        obtain ⟨a₀, ha₀_gp⟩ := (hIH_gp σ).1
        have ha₀_k : a₀ ∈ GoodSet G d σ i := gpSet_subset_goodSet G hd1 hdm hconn σ i ha₀_gp
        let v : Fin m := σ ⟨i, him_lt⟩
        let N : Finset (Fin m) := nonNbrPerm G σ ⟨i, him_lt⟩
        have hN_card : N.card ≤ d - 1 := by
          have hsub : N ⊆ Finset.univ.filter fun j => j ≠ v ∧ ¬ G.Adj j v := by
            intro j hj
            obtain ⟨_, hlt, hna⟩ := Finset.mem_filter.mp hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hna⟩
            intro heq; subst heq; simp [v] at hlt
          exact (Finset.card_le_card hsub).trans (nonNbr_card_le_of_connected G hd1 hdm hconn v)
        let spanN : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range fun j : N => a₀ j.1)
        have hdim_lt : Module.finrank ℝ spanN < d := by
          have hcard_le : (Finset.univ.image fun j : N => a₀ j.1).card ≤ d - 1 :=
            (Finset.card_image_le).trans (by simpa [Fintype.card_coe] using hN_card)
          have hfr : Module.finrank ℝ spanN ≤ (Set.range fun j : N => a₀ j.1).toFinset.card :=
            finrank_span_le_card _
          have h1 : Module.finrank ℝ spanN ≤ d - 1 :=
            hfr.trans (by simpa [Set.toFinset_range] using hcard_le)
          omega
        let B : Matrix N (Fin d) ℝ := Matrix.of fun j r => a₀ j.1 r
        let G_mat := B * B.transpose
        let proj_orth : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
          { toFun := fun w => G_mat.det • w - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ w))
            map_add' := fun w₁ w₂ => by
              rw [smul_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]; abel
            map_smul' := fun c w => by
              rw [smul_comm, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub]
              rfl }
        have hN_sub : N ⊆ prefixSet σ i := fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
        have hli_N : LinearIndependent ℝ (fun j : N => a₀ j.1) :=
          ha₀_gp.2 N hN_sub (by omega)
        have hG_det_ne : G_mat.det ≠ 0 := by
          have hG : G_mat = gramMat N a₀ := by
            ext x y; simp [G_mat, B, gramMat, Matrix.mul_apply, dotProduct]
          rw [hG]
          exact (gramMat_det_ne_zero_iff N a₀).mpr hli_N
        have hex_nz : ∃ w₀ : Fin d → ℝ, proj_orth w₀ ≠ 0 := by
          by_contra hall; push Not at hall
          have hsub_span : ∀ w₀ : Fin d → ℝ, w₀ ∈ spanN := by
            intro w₀
            have h0 := hall w₀
            change G_mat.det • w₀ - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ w₀)) = 0 at h0
            have hw_eq : w₀ = (G_mat.det)⁻¹ • (B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ w₀))) := by
              have h1 := sub_eq_zero.mp h0
              rw [← h1, smul_smul, inv_mul_cancel₀ hG_det_ne, one_smul]
            rw [hw_eq]
            refine Submodule.smul_mem _ _ ?_
            have hBT : B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ w₀)) =
                ∑ j : N, (G_mat.adjugate *ᵥ (B *ᵥ w₀)) j • a₀ j.1 := by
              funext r; simp [B, Matrix.mulVec, dotProduct, mul_comm]
            rw [hBT]
            exact Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          have htop : spanN = ⊤ := eq_top_iff.mpr fun w _ => hsub_span w
          have hrank_top : Module.finrank ℝ spanN = d := by
            rw [htop, finrank_top, Module.finrank_fin_fun]
          omega
        obtain ⟨w₀, hw₀_nz⟩ := hex_nz
        let a' := Function.update a₀ v (proj_orth w₀)
        have hv_not_i : v ∉ prefixSet σ i := by
          intro hv; have := (Finset.mem_filter.mp hv).2; simp [v] at this
        have ha'_eq : ∀ u ∈ prefixSet σ i, a' u = a₀ u := fun u hu =>
          Function.update_of_ne (fun h => hv_not_i (by rw [← h]; exact hu)) _ a₀
        refine ⟨a', ⟨?_, fun k hk => ?_⟩⟩
        · intro u hu w hw huw hna
          have hu' : u = v ∨ u ∈ prefixSet σ i := by
            have := (Finset.mem_filter.mp hu).2
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp this) with hlt | heq
            · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
            · exact .inl (σ.symm.injective (Fin.ext (by simp [v, heq])))
          have hw' : w = v ∨ w ∈ prefixSet σ i := by
            have := (Finset.mem_filter.mp hw).2
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp this) with hlt | heq
            · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩)
            · exact .inl (σ.symm.injective (Fin.ext (by simp [v, heq])))
          have hB_perp : ∀ j : N, dotProduct (a₀ j.1) (proj_orth w₀) = 0 := by
            intro j
            have hmul0 : (B *ᵥ proj_orth w₀) j = 0 := by
              change (B *ᵥ (G_mat.det • w₀ - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ w₀)))) j = 0
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
                show B * B.transpose = G_mat from rfl, Matrix.mulVec_mulVec,
                Matrix.mul_adjugate G_mat, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, Pi.zero_apply]
            simpa [B, Matrix.mulVec, dotProduct] using hmul0
          rcases hu' with rfl | hu_k <;> rcases hw' with rfl | hw_k
          · exact absurd rfl huw
          · rw [ha'_eq w hw_k, dotProduct_comm]
            have hw_mem : w ∈ N := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw_k).2, mt G.adj_symm hna⟩
            simpa [a', v] using hB_perp ⟨w, hw_mem⟩
          · rw [ha'_eq u hu_k]
            have hu_mem : u ∈ N := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu_k).2, hna⟩
            simpa [a', v] using hB_perp ⟨u, hu_mem⟩
          · rw [ha'_eq u hu_k, ha'_eq w hw_k]
            exact ha₀_gp.1 u hu_k w hw_k huw hna
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
          · have hk_mem : σ k ∈ prefixSet σ i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt⟩
            rw [ha'_eq (σ k) hk_mem]
            have hfn_eq : (fun j : nonNbrPerm G σ k => a' j.1) =
                fun j : nonNbrPerm G σ k => a₀ j.1 := by
              funext j
              exact ha'_eq j.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans (Finset.mem_filter.mp j.2).2.1 hlt⟩)
            rw [hfn_eq]
            exact ha₀_k.2 k hlt
          · have hkeq : k = ⟨i, him_lt⟩ := Fin.ext heq
            subst hkeq
            have hσ_eq : a' (σ ⟨i, him_lt⟩) = proj_orth w₀ := by simp [a', v]
            have hfn_eq : (fun j : N => a' j.1) = fun j : N => a₀ j.1 := by
              funext j; exact ha'_eq j.1 (hN_sub j.2)
            rw [hσ_eq]; exact ⟨hw₀_nz, by simpa [N, hfn_eq] using hli_N⟩
      have hgp_all : ∀ σ : Equiv.Perm (Fin m), (GPSet G d (prefixSet σ (i + 1))).Nonempty ∧
          GoodSet G d σ (i + 1) ⊆ closure (GPSet G d (prefixSet σ (i + 1))) := by
        intro σ
        have hT_dense : ∀ T : Finset (Fin m), T ⊆ prefixSet σ (i + 1) → T.card ≤ d →
            GoodSet G d σ (i + 1) ⊆ closure {a ∈ GoodSet G d σ (i + 1) | (gramMat T a).det ≠ 0} := by
          intro T hT_sub hT_card
          have hS_card : (prefixSet σ (i + 1)).card = i + 1 := prefixSet_card σ (by omega)
          have hd_le_S : d ≤ (prefixSet σ (i + 1)).card := by rw [hS_card]; omega
          have hrem_ge : d - T.card ≤ (prefixSet σ (i + 1) \ T).card := by
            rw [Finset.card_sdiff_of_subset hT_sub]; omega
          obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem_ge
          let T' := T ∪ R
          have hT_T' : T ⊆ T' := Finset.subset_union_left
          have hT'_sub : T' ⊆ prefixSet σ (i + 1) :=
            Finset.union_subset hT_sub (hR_sub.trans Finset.sdiff_subset)
          have hT'_card : T'.card = d := by
            have hdisj : Disjoint T R := Finset.disjoint_left.mpr fun z hzT hzR =>
              (Finset.mem_sdiff.mp (hR_sub hzR)).2 hzT
            rw [Finset.card_union_of_disjoint hdisj, hR_card]; omega
          let equivT' : T' ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT'_card])
          let equivRem : (prefixSet σ (i + 1) \ T' : Finset (Fin m)) ≃ Fin (i + 1 - d) :=
            Fintype.equivFinOfCardEq (by
              rw [Fintype.card_coe, Finset.card_sdiff_of_subset hT'_sub, hS_card, hT'_card])
          let equivTail : ((Finset.univ \ prefixSet σ (i + 1)) : Finset (Fin m)) ≃ Fin (m - (i + 1)) :=
            Fintype.equivFinOfCardEq (by
              rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS_card])
          have hex_τ : ∃ τ : Equiv.Perm (Fin m),
              prefixSet τ d = T' ∧ prefixSet τ (i + 1) = prefixSet σ (i + 1) := by
            let f_to : Fin m → Fin m := fun k =>
              if hk1 : k.1 < d then (equivT'.symm ⟨k.1, hk1⟩).1
              else if hk2 : k.1 < i + 1 then (equivRem.symm ⟨k.1 - d, by omega⟩).1
              else (equivTail.symm ⟨k.1 - (i + 1), by omega⟩).1
            have hf_inj : Function.Injective f_to := by
              intro k₁ k₂ heq
              dsimp only [f_to] at heq
              by_cases h1a : k₁.1 < d <;> by_cases h2a : k₂.1 < d
              · rw [dif_pos h1a, dif_pos h2a] at heq
                have := equivT'.symm.injective (Subtype.ext heq)
                exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; exact this)
              · by_cases h2b : k₂.1 < i + 1
                · rw [dif_pos h1a, dif_neg h2a, dif_pos h2b] at heq
                  have hm1 := (equivT'.symm ⟨k₁.1, h1a⟩).2
                  have hm2 := (equivRem.symm ⟨k₂.1 - d, by omega⟩).2
                  rw [heq] at hm1; exact absurd hm1 (Finset.mem_sdiff.mp hm2).2
                · rw [dif_pos h1a, dif_neg h2a, dif_neg h2b] at heq
                  have hm1 := hT'_sub (equivT'.symm ⟨k₁.1, h1a⟩).2
                  have hm2 := (equivTail.symm ⟨k₂.1 - (i + 1), by omega⟩).2
                  rw [heq] at hm1; exact absurd hm1 (Finset.mem_sdiff.mp hm2).2
              · by_cases h1b : k₁.1 < i + 1
                · rw [dif_neg h1a, dif_pos h1b, dif_pos h2a] at heq
                  have hm1 := (equivRem.symm ⟨k₁.1 - d, by omega⟩).2
                  have hm2 := (equivT'.symm ⟨k₂.1, h2a⟩).2
                  rw [← heq] at hm2; exact absurd hm2 (Finset.mem_sdiff.mp hm1).2
                · rw [dif_neg h1a, dif_neg h1b, dif_pos h2a] at heq
                  have hm1 := (equivTail.symm ⟨k₁.1 - (i + 1), by omega⟩).2
                  have hm2 := hT'_sub (equivT'.symm ⟨k₂.1, h2a⟩).2
                  rw [← heq] at hm2; exact absurd hm2 (Finset.mem_sdiff.mp hm1).2
              · by_cases h1b : k₁.1 < i + 1 <;> by_cases h2b : k₂.1 < i + 1
                · rw [dif_neg h1a, dif_pos h1b, dif_neg h2a, dif_pos h2b] at heq
                  have := equivRem.symm.injective (Subtype.ext heq)
                  have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
                · rw [dif_neg h1a, dif_pos h1b, dif_neg h2a, dif_neg h2b] at heq
                  have hm1 := Finset.sdiff_subset (equivRem.symm ⟨k₁.1 - d, by omega⟩).2
                  have hm2 := (equivTail.symm ⟨k₂.1 - (i + 1), by omega⟩).2
                  rw [heq] at hm1; exact absurd hm1 (Finset.mem_sdiff.mp hm2).2
                · rw [dif_neg h1a, dif_neg h1b, dif_neg h2a, dif_pos h2b] at heq
                  have hm1 := (equivTail.symm ⟨k₁.1 - (i + 1), by omega⟩).2
                  have hm2 := Finset.sdiff_subset (equivRem.symm ⟨k₂.1 - d, by omega⟩).2
                  rw [← heq] at hm2; exact absurd hm2 (Finset.mem_sdiff.mp hm1).2
                · rw [dif_neg h1a, dif_neg h1b, dif_neg h2a, dif_neg h2b] at heq
                  have := equivTail.symm.injective (Subtype.ext heq)
                  have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
            let τ := Equiv.ofBijective f_to ((Fintype.bijective_iff_injective_and_card f_to).mpr ⟨hf_inj, rfl⟩)
            refine ⟨τ, ?_, ?_⟩
            · ext z
              simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hz
                have hfz : f_to (τ.symm z) = z := τ.apply_symm_apply z
                dsimp only [f_to] at hfz
                rw [dif_pos hz] at hfz
                rw [← hfz]
                exact (equivT'.symm _).2
              · intro hz
                let k : Fin m := ⟨(equivT' ⟨z, hz⟩).1, lt_of_lt_of_le (equivT' ⟨z, hz⟩).2 hdm⟩
                have hfk : τ k = z := by
                  change f_to k = z
                  dsimp only [f_to]
                  rw [dif_pos (equivT' ⟨z, hz⟩).2]
                  have hk_eta : (⟨k.1, (equivT' ⟨z, hz⟩).2⟩ : Fin d) = equivT' ⟨z, hz⟩ :=
                    Fin.ext rfl
                  rw [hk_eta, equivT'.symm_apply_apply]
                rw [τ.symm_apply_eq.mpr hfk.symm]
                exact (equivT' ⟨z, hz⟩).2
            · ext z
              simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hz
                have hfz : f_to (τ.symm z) = z := τ.apply_symm_apply z
                dsimp only [f_to] at hfz
                by_cases h1 : (τ.symm z).1 < d
                · rw [dif_pos h1] at hfz
                  have hm := hT'_sub (equivT'.symm ⟨(τ.symm z).1, h1⟩).2
                  rw [hfz] at hm
                  exact (Finset.mem_filter.mp hm).2
                · by_cases h2 : (τ.symm z).1 < i + 1
                  · rw [dif_neg h1, dif_pos h2] at hfz
                    have hm := Finset.sdiff_subset (equivRem.symm ⟨(τ.symm z).1 - d, by omega⟩).2
                    rw [hfz] at hm
                    exact (Finset.mem_filter.mp hm).2
                  · exact absurd hz h2
              · intro hz
                have hz_mem : z ∈ prefixSet σ (i + 1) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
                by_cases hzT' : z ∈ T'
                · let k : Fin m := ⟨(equivT' ⟨z, hzT'⟩).1, lt_of_lt_of_le (equivT' ⟨z, hzT'⟩).2 hdm⟩
                  have hfk : τ k = z := by
                    change f_to k = z
                    dsimp only [f_to]
                    rw [dif_pos (equivT' ⟨z, hzT'⟩).2]
                    have hk_eta : (⟨k.1, (equivT' ⟨z, hzT'⟩).2⟩ : Fin d) = equivT' ⟨z, hzT'⟩ :=
                      Fin.ext rfl
                    rw [hk_eta, equivT'.symm_apply_apply]
                  rw [τ.symm_apply_eq.mpr hfk.symm]
                  exact lt_of_lt_of_le (equivT' ⟨z, hzT'⟩).2 (by omega)
                · have hz_rem : z ∈ prefixSet σ (i + 1) \ T' := Finset.mem_sdiff.mpr ⟨hz_mem, hzT'⟩
                  let r := equivRem ⟨z, hz_rem⟩
                  let k : Fin m := ⟨d + r.1, by omega⟩
                  have hfk : τ k = z := by
                    change f_to k = z
                    dsimp only [f_to]
                    have hnot : ¬ k.1 < d := by dsimp [k]; omega
                    have hlt : k.1 < i + 1 := by dsimp [k]; omega
                    rw [dif_neg hnot, dif_pos hlt]
                    have hk_eta : (⟨k.1 - d, by omega⟩ : Fin (i + 1 - d)) = r := by
                      ext; simp [k]
                    rw [hk_eta, equivRem.symm_apply_apply]
                  rw [τ.symm_apply_eq.mpr hfk.symm]
                  dsimp [k]; omega
          obtain ⟨τ, hτd, hτi⟩ := hex_τ
          have hlift_T' : ∀ k : ℕ, d ≤ k → k ≤ i + 1 →
              GoodSet G d τ k ⊆ closure {a ∈ GoodSet G d τ k | (gramMat T' a).det ≠ 0} := by
            intro k hdk hki
            induction k, hdk using Nat.le_induction with
            | base =>
              refine (goodSet_base_d G hd1 hdm hconn τ).2.trans (closure_mono ?_)
              intro a ha
              refine ⟨gpSet_subset_goodSet G hd1 hdm hconn τ d ha, ?_⟩
              rw [gramMat_det_ne_zero_iff]
              exact ha.2 T' (hτd ▸ Finset.Subset.rfl) (by omega)
            | @succ k hdk ihk =>
              have hki_lt : k < m := by omega
              have hP_loc : ∀ (a b : Fin m → Fin d → ℝ), (∀ u ∈ prefixSet τ k, a u = b u) →
                  ((gramMat T' a).det ≠ 0 ↔ (gramMat T' b).det ≠ 0) := by
                have hdet_eq : ∀ (x y : Fin m → Fin d → ℝ), (∀ u ∈ prefixSet τ k, x u = y u) →
                    gramMat T' x = gramMat T' y := by
                  intro x y hxy
                  ext p q
                  have hp : p.1 ∈ prefixSet τ k := by
                    have hpd : p.1 ∈ prefixSet τ d := by rw [hτd]; exact p.2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      lt_of_lt_of_le (Finset.mem_filter.mp hpd).2 hdk⟩
                  have hq : q.1 ∈ prefixSet τ k := by
                    have hqd : q.1 ∈ prefixSet τ d := by rw [hτd]; exact q.2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      lt_of_lt_of_le (Finset.mem_filter.mp hqd).2 hdk⟩
                  simp [gramMat, hxy p.1 hp, hxy q.1 hq]
                intro a b hab
                rw [hdet_eq a b hab]
              exact lift_dense_step G τ hki_lt (fun a => (gramMat T' a).det ≠ 0) hP_loc
                (ihk (Nat.le_of_succ_le hki))
          obtain ⟨a_τ₀, ha_τ₀⟩ := hgood_extend τ
          have hcl_τ := hlift_T' (i + 1) (by omega) le_rfl ha_τ₀
          obtain ⟨U_τ, hU_τ_open, hGood_τ⟩ := isOpen_goodSet_within_orth G d τ (i + 1)
          have hopen_T' : IsOpen (U_τ ∩ {a | (gramMat T' a).det ≠ 0}) :=
            hU_τ_open.inter (isOpen_ne.preimage (continuous_gramMat_det T'))
          have hne_τ_T' : (GoodSet G d τ (i + 1) ∩ {a | (gramMat T' a).det ≠ 0}).Nonempty := by
            rw [mem_closure_iff] at hcl_τ
            obtain ⟨b, _, hb⟩ := hcl_τ Set.univ isOpen_univ trivial
            exact ⟨b, hb⟩
          obtain ⟨a_τ₁, ha_τ₁_good, ha_τ₁_det⟩ := hne_τ_T'
          have hcl_ats := (hats_all τ σ hτi).1 ha_τ₁_good
          rw [mem_closure_iff] at hcl_ats
          obtain ⟨a_σ₁, ha_σ₁_mem, ha_σ₁_good⟩ := hcl_ats
            (U_τ ∩ {a | (gramMat T' a).det ≠ 0}) hopen_T'
            ⟨((hGood_τ ▸ ha_τ₁_good) : a_τ₁ ∈ OrthSet G d (prefixSet τ (i + 1)) ∩ U_τ).2, ha_τ₁_det⟩
          have hT'_dense_σ := poly_line_dense_goodSet G σ (i + 1) T' hT'_sub
            ⟨a_σ₁, ha_σ₁_good.2, ha_σ₁_mem.2⟩
          refine hT'_dense_σ.trans (closure_mono ?_)
          rintro a ⟨ha_good, ha_det⟩
          refine ⟨ha_good, ?_⟩
          have hli_T' := (gramMat_det_ne_zero_iff T' a).mp ha_det
          let emb : T ↪ T' := ⟨fun x => ⟨x.1, hT_T' x.2⟩,
            fun x₁ x₂ h => Subtype.ext (Subtype.mk.inj h)⟩
          exact (gramMat_det_ne_zero_iff T a).mpr (hli_T'.comp emb emb.injective)
        let Ts := (prefixSet σ (i + 1)).powerset.filter fun T => T.card ≤ d
        have hdense_all : GoodSet G d σ (i + 1) ⊆
            closure {a ∈ GoodSet G d σ (i + 1) | ∀ T ∈ Ts, (gramMat T a).det ≠ 0} := by
          obtain ⟨U_σ, hU_σ_open, hGood_σ⟩ := isOpen_goodSet_within_orth G d σ (i + 1)
          have hinter : ∀ (F : Finset (Finset (Fin m))), F ⊆ Ts →
              GoodSet G d σ (i + 1) ⊆
                closure {a ∈ GoodSet G d σ (i + 1) | ∀ T ∈ F, (gramMat T a).det ≠ 0} := by
            intro F hF
            induction F using Finset.induction with
            | empty =>
              refine subset_closure.trans (closure_mono ?_)
              intro a ha; exact ⟨ha, fun T hT => by simp at hT⟩
            | @insert T F' _ ihF =>
              have hT_Ts : T ∈ Ts := hF (Finset.mem_insert_self T F')
              have hF'_Ts : F' ⊆ Ts := fun x hx => hF (Finset.mem_insert_of_mem hx)
              have ih1 := ihF hF'_Ts
              have ih2 := hT_dense T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT_Ts).1)
                (Finset.mem_filter.mp hT_Ts).2
              intro a ha
              rw [mem_closure_iff]
              intro W hW haW
              have haU : a ∈ U_σ := ((hGood_σ ▸ ha) : a ∈ OrthSet G d (prefixSet σ (i + 1)) ∩ U_σ).2
              have hcl1 := ih1 ha
              rw [mem_closure_iff] at hcl1
              obtain ⟨b, hbW, hb_good, hbF'⟩ := hcl1 (W ∩ U_σ) (hW.inter hU_σ_open) ⟨haW, haU⟩
              have hU_F' : IsOpen (W ∩ U_σ ∩ ⋂ T' ∈ F', {x | (gramMat T' x).det ≠ 0}) :=
                (hW.inter hU_σ_open).inter
                  (isOpen_biInter_finset fun T' _ => isOpen_ne.preimage (continuous_gramMat_det T'))
              have hb_mem : b ∈ W ∩ U_σ ∩ ⋂ T' ∈ F', {x | (gramMat T' x).det ≠ 0} := by
                refine ⟨hbW, ?_⟩
                simp only [Set.mem_iInter, Set.mem_ofPred_eq]
                exact hbF'
              have hcl2 := ih2 hb_good
              rw [mem_closure_iff] at hcl2
              obtain ⟨c, hc_mem, hc_good, hcT⟩ := hcl2 _ hU_F' hb_mem
              refine ⟨c, hc_mem.1.1, hc_good, fun T' hT' => ?_⟩
              rcases Finset.mem_insert.mp hT' with rfl | hT'F'
              · exact hcT
              · have hc_i := hc_mem.2
                simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hc_i
                exact hc_i T' hT'F'
          exact hinter Ts Finset.Subset.rfl
        have hsub_gp : {a ∈ GoodSet G d σ (i + 1) | ∀ T ∈ Ts, (gramMat T a).det ≠ 0} ⊆
            GPSet G d (prefixSet σ (i + 1)) := by
          rintro a ⟨ha_good, ha_det⟩
          refine ⟨ha_good.1, fun T hT_sub hT_card => ?_⟩
          have hT_Ts : T ∈ Ts := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_sub, hT_card⟩
          exact (gramMat_det_ne_zero_iff T a).mp (ha_det T hT_Ts)
        have hcl_gp := hdense_all.trans (closure_mono hsub_gp)
        obtain ⟨a₀, ha₀⟩ := hgood_extend σ
        have hcl_a₀ := hcl_gp ha₀
        rw [mem_closure_iff] at hcl_a₀
        obtain ⟨a_gp, _, ha_gp⟩ := hcl_a₀ Set.univ isOpen_univ trivial
        exact ⟨⟨a_gp, ha_gp⟩, hcl_gp⟩
      exact ⟨hgp_all, hats_all⟩
  obtain ⟨⟨a, ha_orth, ha_gp⟩, _⟩ := (hmain m hdm le_rfl).1 (Equiv.refl (Fin m))
  have hpref_univ : prefixSet (Equiv.refl (Fin m)) m = Finset.univ := by
    ext j; simp [prefixSet]
  rw [hpref_univ] at ha_orth ha_gp
  exact ⟨a, ⟨fun u v huv hna => ha_orth u (Finset.mem_univ u) v (Finset.mem_univ v) huv hna,
    fun S hS => ha_gp S (Finset.subset_univ S) hS⟩⟩

private lemma lem_integral_orthogonal {k m : ℕ} (hk : 3 ≤ k) (H : LooplessMultigraph k m)
    (hconn : H.Connected) :
    let ℓ := multigraphMinCut (by omega : 2 ≤ k) H
    let d := m - ℓ
    1 ≤ d ∧ ∃ c : Fin m → Fin d → ℤ,
      IsGeneralPositionOrthogonalRep (lineGraph H) ℤ c := by
  dsimp only
  set ℓ := multigraphMinCut (by omega : 2 ≤ k) H
  set d := m - ℓ
  have hℓ_pos : 1 ≤ ℓ := multigraphMinCut_pos_of_connected (by omega) hconn
  have hℓ_lt_m : ℓ < m := by
    have hdeg : ∀ v : Fin k, ℓ ≤ multigraphCutSize H {v} := fun v =>
      Finset.inf'_le (multigraphCutSize H) (singleton_mem_properCuts (by omega) v)
    have hsum : k * ℓ ≤ 2 * m := by
      calc k * ℓ = ∑ _ : Fin k, ℓ := by simp
        _ ≤ ∑ v : Fin k, multigraphCutSize H {v} := Finset.sum_le_sum fun v _ => hdeg v
        _ = 2 * m := sum_multigraphCutSize_singleton H
    nlinarith
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hd_le_m : d ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; dsimp [d]; omega
  have hLG_conn : IsVertexConnected (lineGraph H) (m - d) := by
    have hsub_eq : m - d = ℓ := by dsimp [d]; omega
    rw [hsub_eq]
    refine ⟨?_, fun S_del hS_lt ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ => ?_⟩
    · rw [Fintype.card_fin]; omega
    · let G_rem : SimpleGraph (Fin k) :=
        { Adj := fun u v => ∃ e : Fin m, e ∉ (S_del : Set (Fin m)) ∧
            ((H.src e = u ∧ H.dst e = v) ∨ (H.src e = v ∧ H.dst e = u))
          symm := ⟨fun _ _ ⟨e, he, hor⟩ => ⟨e, he, hor.symm⟩⟩
          loopless := ⟨fun _ ⟨e, _, hor⟩ => by
            have hlt := H.src_lt_dst e
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hlt.ne (h1.trans h2.symm)⟩ }
      have hG_rem_pre : G_rem.Preconnected := by
        let x₀ : Fin k := ⟨0, by omega⟩
        let Comp : Finset (Fin k) := Finset.univ.filter fun y => G_rem.Reachable x₀ y
        have hx₀_mem : x₀ ∈ Comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
        have hComp_univ : Comp = Finset.univ := by
          by_contra hne_u
          have hComp_cut : Comp ∈ properCuts k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₀, hx₀_mem⟩, hne_u⟩
          have hcut_ge : ℓ ≤ multigraphCutSize H Comp :=
            Finset.inf'_le (multigraphCutSize H) hComp_cut
          have hsub_del : (Finset.univ.filter fun e : Fin m =>
              (H.src e ∈ Comp ∧ H.dst e ∉ Comp) ∨ (H.src e ∉ Comp ∧ H.dst e ∈ Comp)) ⊆ S_del := by
            intro e he
            have hcross := (Finset.mem_filter.mp he).2
            by_contra he_not
            have he_s : e ∉ (S_del : Set (Fin m)) := he_not
            rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hr1 : G_rem.Reachable x₀ (H.src e) := (Finset.mem_filter.mp h1).2
              have hadj : G_rem.Adj (H.src e) (H.dst e) := ⟨e, he_s, .inl ⟨rfl, rfl⟩⟩
              exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.trans hadj.reachable⟩)
            · have hr2 : G_rem.Reachable x₀ (H.dst e) := (Finset.mem_filter.mp h2).2
              have hadj : G_rem.Adj (H.dst e) (H.src e) := ⟨e, he_s, .inr ⟨rfl, rfl⟩⟩
              exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2.trans hadj.reachable⟩)
          have hcard_le := Finset.card_le_card hsub_del
          dsimp [multigraphCutSize] at hcut_ge; omega
        intro u v
        have hu : G_rem.Reachable x₀ u :=
          (Finset.mem_filter.mp (hComp_univ ▸ Finset.mem_univ u)).2
        have hv : G_rem.Reachable x₀ v :=
          (Finset.mem_filter.mp (hComp_univ ▸ Finset.mem_univ v)).2
        exact hu.symm.trans hv
      have hwalk_lift : ∀ {u v : Fin k} (p : G_rem.Walk u v) (f₁ f₂ : Fin m)
          (hf₁ : f₁ ∉ (S_del : Set (Fin m))) (hf₂ : f₂ ∉ (S_del : Set (Fin m))),
          H.Incident f₁ u → H.Incident f₂ v →
          ((lineGraph H).induce (S_del : Set (Fin m))ᶜ).Reachable ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ := by
        intro u v p
        induction p with
        | @nil u =>
          intro f₁ f₂ hf₁ hf₂ inc₁ inc₂
          by_cases hfeq : f₁ = f₂
          · subst hfeq; exact .rfl
          · exact SimpleGraph.Adj.reachable ⟨hfeq, u, inc₁, inc₂⟩
        | @cons u x v hadj p' ih =>
          intro f₁ f₂ hf₁ hf₂ inc₁ inc₂
          obtain ⟨em, hem_s, ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩⟩ := hadj
          · have inc_u : H.Incident em u := .inl hsrc.symm
            have inc_x : H.Incident em x := .inr hdst.symm
            have hstep : ((lineGraph H).induce (S_del : Set (Fin m))ᶜ).Reachable ⟨f₁, hf₁⟩ ⟨em, hem_s⟩ := by
              by_cases hfeq : f₁ = em
              · subst hfeq; exact .rfl
              · exact SimpleGraph.Adj.reachable ⟨hfeq, u, inc₁, inc_u⟩
            exact hstep.trans (ih em f₂ hem_s hf₂ inc_x inc₂)
          · have inc_u : H.Incident em u := .inr hdst.symm
            have inc_x : H.Incident em x := .inl hsrc.symm
            have hstep : ((lineGraph H).induce (S_del : Set (Fin m))ᶜ).Reachable ⟨f₁, hf₁⟩ ⟨em, hem_s⟩ := by
              by_cases hfeq : f₁ = em
              · subst hfeq; exact .rfl
              · exact SimpleGraph.Adj.reachable ⟨hfeq, u, inc₁, inc_u⟩
            exact hstep.trans (ih em f₂ hem_s hf₂ inc_x inc₂)
      obtain ⟨p⟩ := hG_rem_pre (H.src e₁) (H.src e₂)
      exact hwalk_lift p e₁ e₂ he₁ he₂ (.inl rfl) (.inl rfl)
  have hnonNbr_card : ∀ i : Fin m, (nonNbrPrefix H i).card ≤ d := by
    intro i
    let N_i : Finset (Fin m) := Finset.univ.filter fun j => (lineGraph H).Adj i j
    have hNi_ge : ℓ ≤ N_i.card := by
      by_contra hlt; push Not at hlt
      have hsub_eq : m - d = ℓ := by dsimp [d]; omega
      have hNi_lt : N_i.card < m - d := hsub_eq ▸ hlt
      have hcard_ins : (insert i N_i).card < m := by
        calc (insert i N_i).card ≤ N_i.card + 1 := Finset.card_insert_le i N_i
          _ ≤ ℓ := hlt
          _ < m := hℓ_lt_m
      obtain ⟨w, hw_not⟩ : ∃ w : Fin m, w ∉ insert i N_i := by
        by_contra hall; push Not at hall
        have heq : insert i N_i = Finset.univ :=
          Finset.ext fun x => ⟨fun _ => Finset.mem_univ x, fun _ => hall x⟩
        rw [heq, Finset.card_fin] at hcard_ins; omega
      have hi_s : i ∉ (N_i : Set (Fin m)) :=
        fun hi => (lineGraph H).loopless.irrefl i (Finset.mem_filter.mp hi).2
      have hw_ne_i : w ≠ i := fun h => hw_not (h ▸ Finset.mem_insert_self i N_i)
      have hw_s : w ∉ (N_i : Set (Fin m)) := fun hw => hw_not (Finset.mem_insert_of_mem hw)
      obtain ⟨p⟩ := hLG_conn.2 N_i hNi_lt ⟨i, hi_s⟩ ⟨w, hw_s⟩
      cases p with
      | nil => exact hw_ne_i rfl
      | @cons _ u _ hadj _ =>
        exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, hadj⟩)
    let M_i : Finset (Fin m) := Finset.univ.filter fun j => j ≠ i ∧ ¬ (lineGraph H).Adj i j
    have hdisj : Disjoint N_i M_i := Finset.disjoint_left.mpr fun j hj1 hj2 =>
      (Finset.mem_filter.mp hj2).2.2 (Finset.mem_filter.mp hj1).2
    have hunion : N_i ∪ M_i = Finset.univ.erase i := by
      ext j; simp only [Finset.mem_union, N_i, M_i, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨hne, _⟩)
        · exact ⟨h.ne', trivial⟩
        · exact ⟨hne, trivial⟩
      · rintro ⟨hne, _⟩
        by_cases h : (lineGraph H).Adj i j
        · exact .inl h
        · exact .inr ⟨hne, h⟩
    have hsum_card : N_i.card + M_i.card = m - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hsub : nonNbrPrefix H i ⊆ M_i := fun j hj => by
      obtain ⟨_, hlt, hna⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt.ne, mt (lineGraph H).adj_symm hna⟩
    calc (nonNbrPrefix H i).card ≤ M_i.card := Finset.card_le_card hsub
      _ ≤ d := by dsimp [d]; omega
  obtain ⟨a, ha⟩ := lovasz_saks_schrijver_orthogonal_rep (lineGraph H) hd1 (by dsimp [d]; omega) hLG_conn
  have hscale_step : ∀ t : ℕ, ∀ i : Fin m, i.1 < t →
      ∃ c_i : ℝ, c_i ≠ 0 ∧ gramProjStep H a t i = c_i • a i := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hit
      dsimp only [gramProjStep]
      split_ifs with ht
      · by_cases hji : i = ⟨t, ht⟩
        · subst hji
          simp only [Function.update_self]
          set i₀ : Fin m := ⟨t, ht⟩
          set B : Matrix {j : Fin m // j ∈ nonNbrPrefix H i₀} (Fin d) ℝ :=
            Matrix.of fun j r => gramProjStep H a t j.1 r
          set G_mat := B * B.transpose
          have hj_scale : ∀ j : {j : Fin m // j ∈ nonNbrPrefix H i₀},
              ∃ cj : ℝ, cj ≠ 0 ∧ gramProjStep H a t j.1 = cj • a j.1 := fun j =>
            ih j.1 (Finset.mem_filter.mp j.2).2.1
          choose cj hcj_ne hcj_eq using hj_scale
          have hli_B : LinearIndependent ℝ (fun j : {j : Fin m // j ∈ nonNbrPrefix H i₀} =>
              gramProjStep H a t j.1) := by
            have hli_a := ha.2 (nonNbrPrefix H i₀) (hnonNbr_card i₀)
            rw [linearIndependent_iff'] at hli_a ⊢
            intro s g hg j hj
            have hg' : ∑ x ∈ s, (g x * cj x) • a x.1 = 0 := by
              calc ∑ x ∈ s, (g x * cj x) • a x.1
                  = ∑ x ∈ s, g x • (cj x • a x.1) :=
                    Finset.sum_congr rfl fun x _ => mul_smul _ _ _
                _ = ∑ x ∈ s, g x • gramProjStep H a t x.1 :=
                    Finset.sum_congr rfl fun x _ => by rw [← hcj_eq x]
                _ = 0 := hg
            exact (mul_eq_zero.mp (hli_a s (fun x => g x * cj x) hg' j hj)).resolve_right (hcj_ne j)
          have hG_det : G_mat.det ≠ 0 := by
            intro hdet0
            obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
            have hnorm0 : dotProduct (B.transpose *ᵥ w) (B.transpose *ᵥ w) = 0 := by
              have hid : dotProduct (B.transpose *ᵥ w) (B.transpose *ᵥ w) =
                  dotProduct w (G_mat *ᵥ w) := by
                simp only [G_mat, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
                  Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j' _ =>
                  Finset.sum_congr rfl fun r _ => by ring
              rw [hid, hw0, dotProduct_zero]
            have hBTw_zero : ∑ j : {j : Fin m // j ∈ nonNbrPrefix H i₀},
                w j • gramProjStep H a t j.1 = 0 := by
              funext r
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              have hsq_sum : ∑ s : Fin d, ((B.transpose *ᵥ w) s) ^ 2 = 0 := by
                simpa [dotProduct, sq] using hnorm0
              have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).mp hsq_sum
                r (Finset.mem_univ r)
              have hval0 : (B.transpose *ᵥ w) r = 0 := sq_eq_zero_iff.mp hs0
              simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hval0
            have hw_all0 := (linearIndependent_iff'.mp hli_B) Finset.univ w hBTw_zero
            exact hw_ne (funext fun j => hw_all0 j (Finset.mem_univ j))
          have hBa0 : B *ᵥ a i₀ = 0 := by
            funext j
            obtain ⟨hj_lt, hna⟩ := (Finset.mem_filter.mp j.2).2
            have horth := ha.1 hj_lt.ne hna
            have hrow : (fun r => B j r) = cj j • a j.1 := hcj_eq j
            change dotProduct (fun r => B j r) (a i₀) = 0
            rw [hrow, smul_dotProduct, horth, smul_zero]
          refine ⟨G_mat.det, hG_det, ?_⟩
          rw [hBa0, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
        · rw [Function.update_of_ne hji]
          exact ih i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hit) (fun h => hji (Fin.ext h)))
      · exact ih i (by omega)
  let detEmb (e : Fin d ↪ Fin m) (f : Fin m → Fin d → ℝ) : ℝ :=
    (Matrix.of fun r s : Fin d => gramProj H f (e r) s).det
  have hdetEmb_cont : ∀ e : Fin d ↪ Fin m, Continuous (detEmb e) := fun e =>
    continuous_matrix_det fun r s => continuous_gramProjStep H m (e r) s
  have hdetEmb_a : ∀ e : Fin d ↪ Fin m, detEmb e a ≠ 0 := by
    intro e hdet0
    obtain ⟨w, hw_ne, hw0⟩ :=
      Matrix.exists_mulVec_eq_zero_iff.mpr ((Matrix.det_transpose _).trans hdet0)
    let S_e : Finset (Fin m) := Finset.univ.map e
    have hSe_card : S_e.card ≤ d := by rw [Finset.card_map, Finset.card_fin]
    have hli_Se := ha.2 S_e hSe_card
    choose ci hci_ne hci_eq using fun r : Fin d => hscale_step m (e r) (e r).2
    let embS : Fin d ↪ S_e :=
      ⟨fun r => ⟨e r, Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩,
       fun r₁ r₂ h => e.injective (Subtype.mk.inj h)⟩
    have hli_d : LinearIndependent ℝ (fun r : Fin d => a (e r)) := hli_Se.comp embS embS.injective
    have hlin0 : ∑ r : Fin d, (w r * ci r) • a (e r) = 0 := by
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hws := congrFun hw0 s
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Pi.zero_apply] at hws
      rw [← hws]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 := congrFun (hci_eq r) s
      dsimp [gramProj] at *; rw [h1]; ring
    have hw_zero := (linearIndependent_iff'.mp hli_d) Finset.univ (fun r => w r * ci r) hlin0
    exact hw_ne (funext fun r =>
      (mul_eq_zero.mp (hw_zero r (Finset.mem_univ r))).resolve_right (hci_ne r))
  let q_seq (n : ℕ) (i : Fin m) (r : Fin d) : ℚ :=
    ((⌊a i r * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℚ) / ((n + 1 : ℕ) : ℚ)
  let r_seq (n : ℕ) : Fin m → Fin d → ℝ := fun i r => (q_seq n i r : ℝ)
  have htend_r : Filter.Tendsto r_seq Filter.atTop (nhds a) := by
    rw [tendsto_pi_nhds]
    intro i; rw [tendsto_pi_nhds]; intro r
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : r_seq n i r = ((⌊a i r * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      dsimp [r_seq, q_seq]; push_cast; rfl
    have hle1 := Int.floor_le (a i r * ((n + 1 : ℕ) : ℝ))
    have hlt2 := Int.lt_floor_add_one (a i r * ((n + 1 : ℕ) : ℝ))
    have hdiff_nn : 0 ≤ a i r - r_seq n i r := by
      rw [hcast, sub_nonneg, div_le_iff₀ hn1_pos]; exact hle1
    have hdiff_le : a i r - r_seq n i r < 1 / ((n + 1 : ℕ) : ℝ) := by
      have hdiv : a i r - ((⌊a i r * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
          (a i r * ((n + 1 : ℕ) : ℝ) - ((⌊a i r * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ)) /
            ((n + 1 : ℕ) : ℝ) := by field_simp
      rw [hcast, hdiv, div_lt_div_iff_of_pos_right hn1_pos]; linarith
    have h1n_lt : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hn1_pos]
      have hmul := mul_lt_mul_of_pos_right hN hε
      field_simp at hmul
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le.trans h1n_lt
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop, ∀ e : Fin d ↪ Fin m, detEmb e (r_seq n) ≠ 0 :=
    Filter.eventually_all.mpr fun e =>
      ((hdetEmb_cont e).tendsto a |>.comp htend_r).eventually_ne (hdetEmb_a e)
  obtain ⟨n₀, hn₀⟩ := hev_all.exists
  set z_Q : Fin m → Fin d → ℚ := gramProj H (q_seq n₀)
  set D_den : ℕ := ∏ i : Fin m, ∏ r : Fin d, (z_Q i r).den
  have hD_pos : 1 ≤ D_den :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun r _ => (z_Q i r).den_pos
  have hint : ∀ (i : Fin m) (r : Fin d), ∃ z : ℤ, (z : ℚ) = (D_den : ℚ) * z_Q i r := by
    intro i r
    have hdvd1 : (z_Q i r).den ∣ ∏ s : Fin d, (z_Q i s).den :=
      Finset.dvd_prod_of_mem (fun s : Fin d => (z_Q i s).den) (Finset.mem_univ r)
    have hdvd2 : (∏ s : Fin d, (z_Q i s).den) ∣ D_den :=
      Finset.dvd_prod_of_mem (fun x : Fin m => ∏ s : Fin d, (z_Q x s).den) (Finset.mem_univ i)
    obtain ⟨q_quo, hq_quo⟩ := hdvd1.trans hdvd2
    refine ⟨(z_Q i r).num * (q_quo : ℤ), ?_⟩
    push_cast
    rw [hq_quo]; push_cast
    calc ((z_Q i r).num : ℚ) * (q_quo : ℚ)
        = (z_Q i r * ((z_Q i r).den : ℚ)) * (q_quo : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((z_Q i r).den : ℚ) * (q_quo : ℚ)) * z_Q i r := by ring
  choose c hc_eq using hint
  have hc_real : ∀ (i : Fin m) (r : Fin d),
      (c i r : ℝ) = (D_den : ℝ) * gramProj H (r_seq n₀) i r := by
    intro i r
    have hq := congrArg (Rat.castHom ℝ) (hc_eq i r)
    simp only [map_intCast, map_mul, map_natCast] at hq
    rw [hq]; congr 1
    exact map_gramProjStep H (Rat.castHom ℝ) (q_seq n₀) m i r
  refine ⟨hd1, c, ⟨?_, ?_⟩⟩
  · intro u v huv hna
    have horth_R := gramProj_isOrthogonalRep H (r_seq n₀) huv hna
    apply Int.cast_injective (α := ℝ)
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero, hc_real]
    calc ∑ r : Fin d, ((D_den : ℝ) * gramProj H (r_seq n₀) u r) *
            ((D_den : ℝ) * gramProj H (r_seq n₀) v r)
        = (D_den : ℝ) ^ 2 * dotProduct (gramProj H (r_seq n₀) u) (gramProj H (r_seq n₀) v) := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [horth_R, mul_zero]
  · intro S hS_card
    obtain ⟨T, hST, hT_card⟩ := Finset.exists_superset_card_eq hS_card hd_le_m
    let equivT : {x : Fin m // x ∈ T} ≃ Fin d :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])
    let eT : Fin d ↪ Fin m := equivT.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hdet_nz : detEmb eT (r_seq n₀) ≠ 0 := hn₀ eT
    have hli_eT : LinearIndependent ℝ (fun r : Fin d => fun s => (c (eT r) s : ℝ)) := by
      rw [linearIndependent_iff']
      intro u g hg r hr
      let M_sub : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => gramProj H (r_seq n₀) (eT a) b
      have hM_det : M_sub.transpose.det ≠ 0 := (Matrix.det_transpose M_sub).trans_ne hdet_nz
      let w : Fin d → ℝ := fun a => if a ∈ u then g a * (D_den : ℝ) else 0
      have hw0 : M_sub.transpose *ᵥ w = 0 := by
        funext b
        have hb := congrFun hg b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc_real] at hb
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_sub, Matrix.of_apply,
          w, Pi.zero_apply, mul_ite, mul_zero, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (· ∈ u) = u := by ext a; simp
        rw [hfilt, ← hb]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hw_all0 : w = 0 := by
        by_contra hne
        exact hM_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hne, hw0⟩)
      have hwr : g r * (D_den : ℝ) = 0 := by simpa [w, hr] using congrFun hw_all0 r
      exact (mul_eq_zero.mp hwr).resolve_right (by positivity)
    let inclS : S → Fin d := fun v => equivT ⟨v.1, hST v.2⟩
    have hincl_inj : Function.Injective inclS := fun v₁ v₂ h => by
      have h1 := equivT.injective h
      exact Subtype.ext (Subtype.mk.inj h1)
    have heT_incl : ∀ v : S, eT (inclS v) = v.1 := fun v => by simp [eT, inclS]
    have hli_S_R : LinearIndependent ℝ (fun v : S => fun s => (c v.1 s : ℝ)) := by
      have hcomp := hli_eT.comp inclS hincl_inj
      simpa [Function.comp_def, heT_incl] using hcomp
    rw [linearIndependent_iff'] at hli_S_R ⊢
    intro u g hg v hv
    have hg_R : ∑ x ∈ u, (g x : ℝ) • (fun s : Fin d => (c x.1 s : ℝ)) = 0 := by
      funext s
      have hs := congrFun hg s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
      exact_mod_cast hs
    exact Int.cast_eq_zero.mp (hli_S_R u (fun x => (g x : ℝ)) hg_R v hv)

private lemma degenerates_of_restrict {K : Type u} [Field K] {d : ℕ} {X Y : TensorObj K d}
    (h : TensorObj.Restrict X Y) : DegeneratesOfOrder X Y 0 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨PolyFamily.ofRestrict f, fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
  dsimp [PolyFamily.coeff, PolyFamily.ofRestrict]
  rw [sum_antidiagonalTuple_zero]
  simpa using hf

private noncomputable def finsuppConv {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] (mul : A →+ B →+ C) (f : ℕ →₀ A) (g : ℕ →₀ B) : ℕ →₀ C :=
  f.sum fun a x => g.sum fun b y => Finsupp.single (a + b) (mul x y)

private lemma finsuppConv_apply {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    (mul : A →+ B →+ C) (f : ℕ →₀ A) (g : ℕ →₀ B) (n : ℕ) :
    finsuppConv mul f g n = ∑ ab ∈ antidiagonal n, mul (f ab.1) (g ab.2) := by
  dsimp [finsuppConv]
  simp only [Finsupp.sum_apply, Finsupp.single_apply]
  have hf : ∀ a ∉ f.support, (∑ b ∈ g.support, if a + b = n then mul (f a) (g b) else 0) = 0 :=
    fun a ha => Finset.sum_eq_zero fun b _ => by
      rw [Finsupp.notMem_support_iff.mp ha, map_zero, AddMonoidHom.zero_apply, ite_self]
  have hg : ∀ a, ∀ b ∉ g.support, (if a + b = n then mul (f a) (g b) else 0) = 0 :=
    fun a b hb => by rw [Finsupp.notMem_support_iff.mp hb, map_zero, ite_self]
  calc ∑ a ∈ f.support, ∑ b ∈ g.support, (if a + b = n then mul (f a) (g b) else 0)
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ g.support, (if a + b = n then mul (f a) (g b) else 0) := by
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := f.support) (s₂ := f.support ∪ Finset.range (n + 1))
          Finset.subset_union_left (fun a ha => hf a (Finset.mem_sdiff.mp ha).2) fun _ _ => rfl).trans ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (n + 1)) (s₂ := f.support ∪ Finset.range (n + 1))
          Finset.subset_union_right (fun a ha => ?_) fun _ _ => rfl).symm
        have ha' : n + 1 ≤ a := by
          have := (Finset.mem_sdiff.mp ha).2
          rw [Finset.mem_range, not_lt] at this; exact this
        exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
    _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (if a + b = n then mul (f a) (g b) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := g.support) (s₂ := g.support ∪ Finset.range (n + 1))
          Finset.subset_union_left (fun b hb => hg a b (Finset.mem_sdiff.mp hb).2) fun _ _ => rfl).trans ?_
        refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (n + 1)) (s₂ := g.support ∪ Finset.range (n + 1))
          Finset.subset_union_right (fun b hb => ?_) fun _ _ => rfl).symm
        have hb' : n + 1 ≤ b := by
          have := (Finset.mem_sdiff.mp hb).2
          rw [Finset.mem_range, not_lt] at this; exact this
        exact if_neg (by omega)
    _ = ∑ ab ∈ antidiagonal n, mul (f ab.1) (g ab.2) := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_filter (p := fun ab : ℕ × ℕ => ab.1 + ab.2 = n)]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_antidiagonal]
        omega

private lemma sum_antidiagonalTuple_pi_antidiagonal {M : Type*} [AddCommMonoid M]
    (d k : ℕ) (g : (Fin d → ℕ) → (Fin d → ℕ) → M) :
    (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2)) =
    ∑ kk ∈ antidiagonal k,
      ∑ u ∈ Finset.Nat.antidiagonalTuple d kk.1,
        ∑ v ∈ Finset.Nat.antidiagonalTuple d kk.2, g u v := by
  let S₁ := Σ j : {j : Fin d → ℕ // j ∈ Finset.Nat.antidiagonalTuple d k},
    ((i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j.1 i)})
  let S₂ := Σ kk : {kk : ℕ × ℕ // kk ∈ antidiagonal k},
    {u : Fin d → ℕ // u ∈ Finset.Nat.antidiagonalTuple d kk.1.1} ×
    {v : Fin d → ℕ // v ∈ Finset.Nat.antidiagonalTuple d kk.1.2}
  let e : S₁ ≃ S₂ :=
    { toFun := fun ⟨j, ab⟩ =>
        ⟨⟨(∑ i, (ab i).1.1, ∑ i, (ab i).1.2), mem_antidiagonal.mpr <| by
          have hj := Finset.Nat.mem_antidiagonalTuple.mp j.2
          have hab : ∀ i, (ab i).1.1 + (ab i).1.2 = j.1 i := fun i =>
            mem_antidiagonal.mp (ab i).2
          rw [← Finset.sum_add_distrib]
          simpa [hab] using hj⟩,
         (⟨fun i => (ab i).1.1, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩,
          ⟨fun i => (ab i).1.2, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩)⟩
      invFun := fun ⟨kk, u, v⟩ =>
        ⟨⟨fun i => u.1 i + v.1 i, Finset.Nat.mem_antidiagonalTuple.mpr <| by
          rw [Finset.sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp u.2,
            Finset.Nat.mem_antidiagonalTuple.mp v.2]
          exact mem_antidiagonal.mp kk.2⟩,
         fun i => ⟨(u.1 i, v.1 i), mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨⟨j, hj⟩, ab⟩ => by
        have hab : ∀ i, (ab i).1.1 + (ab i).1.2 = j i := fun i =>
          mem_antidiagonal.mp (ab i).2
        have hfun : (fun i => (ab i).1.1 + (ab i).1.2) = j := funext hab
        refine Sigma.ext (Subtype.ext hfun) ?_
        refine Function.hfunext rfl fun i₁ i₂ hi => ?_
        subst hi
        exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hab i₁])).mpr rfl
      right_inv := fun ⟨⟨⟨k₁, k₂⟩, hkk⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        have h1 : ∑ i, u i = k₁ := Finset.Nat.mem_antidiagonalTuple.mp hu
        have h2 : ∑ i, v i = k₂ := Finset.Nat.mem_antidiagonalTuple.mp hv
        refine Sigma.ext (Subtype.ext (Prod.ext h1 h2)) ?_
        refine heq_of_eqRec_eq (by subst h1 h2; rfl) ?_
        subst h1 h2; rfl }
  have lhs_eq : (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2)) =
      ∑ x : S₁, g (fun i => (x.2 i).1.1) (fun i => (x.2 i).1.2) := by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_attach (Finset.Nat.antidiagonalTuple d k) (fun j =>
      ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
        g (fun i => (ab i).1.1) (fun i => (ab i).1.2))).symm
  have rhs_eq : (∑ kk ∈ antidiagonal k,
      ∑ u ∈ Finset.Nat.antidiagonalTuple d kk.1,
        ∑ v ∈ Finset.Nat.antidiagonalTuple d kk.2, g u v) =
      ∑ y : S₂, g y.2.1.1 y.2.2.1 := by
    rw [Fintype.sum_sigma, ← Finset.sum_attach (antidiagonal k)]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_attach (Finset.Nat.antidiagonalTuple d kk.1.1)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_attach (Finset.Nat.antidiagonalTuple d kk.1.2) (fun v => g u.1 v)).symm
  rw [lhs_eq, rhs_eq]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private lemma piTensorProduct_map_sum {K : Type u} [Field K] {d : ℕ}
    {V W : Fin d → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    (f : ∀ i, ι i → (V i →ₗ[K] W i)) (t : PiTensorProduct K V) :
    PiTensorProduct.map (fun i => ∑ j : ι i, f i j) t =
      ∑ g : (i : Fin d) → ι i, PiTensorProduct.map (fun i => f i (g i)) t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [_root_.map_smul, PiTensorProduct.map_tprod, LinearMap.sum_apply, ← Finset.smul_sum]
    congr 1
    exact MultilinearMap.map_sum (PiTensorProduct.tprod K) (fun i j => f i j (v i))
  | add x y ihx ihy =>
    simp only [_root_.map_add, ihx, ihy, Finset.sum_add_distrib]

private lemma degeneratesOfOrder_kron {K : Type u} [Field K] {d : ℕ}
    {X₁ Y₁ X₂ Y₂ : TensorObj K d} {h₁ h₂ : ℕ}
    (hX₁ : DegeneratesOfOrder X₁ Y₁ h₁) (hX₂ : DegeneratesOfOrder X₂ Y₂ h₂) :
    DegeneratesOfOrder (X₁.kron X₂) (Y₁.kron Y₂) (h₁ + h₂) := by
  obtain ⟨Φ₁, h1lt, h1eq⟩ := hX₁
  obtain ⟨Φ₂, h2lt, h2eq⟩ := hX₂
  let tmulHom (i : Fin d) : (Y₁.V i →ₗ[K] X₁.V i) →+ (Y₂.V i →ₗ[K] X₂.V i) →+
      (Y₁.V i ⊗[K] Y₂.V i →ₗ[K] X₁.V i ⊗[K] X₂.V i) :=
    { toFun := fun L₁ =>
        { toFun := fun L₂ => TensorProduct.map L₁ L₂
          map_zero' := TensorProduct.map_zero_right _
          map_add' := TensorProduct.map_add_right _ }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [TensorProduct.map_add_left] }
  let Φ : PolyFamily (X₁.kron X₂) (Y₁.kron Y₂) :=
    { A := fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) }
  have hinter : ∀ (f₁ : ∀ i, Y₁.V i →ₗ[K] X₁.V i) (f₂ : ∀ i, Y₂.V i →ₗ[K] X₂.V i)
      (t₁ : PiTensorProduct K Y₁.V) (t₂ : PiTensorProduct K Y₂.V),
      PiTensorProduct.map (fun i => TensorProduct.map (f₁ i) (f₂ i)) (interchange t₁ t₂) =
        interchange (PiTensorProduct.map f₁ t₁) (PiTensorProduct.map f₂ t₂) := by
    intro f₁ f₂ t₁ t₂
    induction t₁ using PiTensorProduct.induction_on with
    | smul_tprod c₁ v₁ =>
      induction t₂ using PiTensorProduct.induction_on with
      | smul_tprod c₂ v₂ =>
        have h1 : interchange (tprod K v₁) (tprod K v₂) = tprod K fun i => v₁ i ⊗ₜ[K] v₂ i := by
          simp [interchange, interchangeOuter, interchangeInner]
        have h2 : interchange (tprod K fun i => (f₁ i) (v₁ i)) (tprod K fun i => (f₂ i) (v₂ i)) =
            tprod K fun i => (f₁ i) (v₁ i) ⊗ₜ[K] (f₂ i) (v₂ i) := by
          simp [interchange, interchangeOuter, interchangeInner]
        simp only [_root_.map_smul, LinearMap.smul_apply, h1, PiTensorProduct.map_tprod, h2,
          TensorProduct.map_tmul]
      | add x y ihx ihy => simp only [_root_.map_add, ihx, ihy]
    | add x y ihx ihy => simp only [_root_.map_add, LinearMap.add_apply, ihx, ihy]
  have hcoeff : ∀ k : ℕ, Φ.coeff k =
      ∑ kk ∈ antidiagonal k, interchange (Φ₁.coeff kk.1) (Φ₂.coeff kk.2) := by
    intro k
    change (∑ j ∈ Finset.Nat.antidiagonalTuple d k,
        (PiTensorProduct.map fun i => (finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i)) (j i))
          (interchange Y₁.t Y₂.t)) =
      ∑ kk ∈ antidiagonal k, interchange (Φ₁.coeff kk.1) (Φ₂.coeff kk.2)
    have h1 : ∀ j ∈ Finset.Nat.antidiagonalTuple d k,
        PiTensorProduct.map (fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) (j i))
          (interchange Y₁.t Y₂.t) =
        ∑ ab : (i : Fin d) → {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
          interchange (PiTensorProduct.map (fun i => Φ₁.A i (ab i).1.1) Y₁.t)
            (PiTensorProduct.map (fun i => Φ₂.A i (ab i).1.2) Y₂.t) := by
      intro j _
      have hsum : (fun i => finsuppConv (tmulHom i) (Φ₁.A i) (Φ₂.A i) (j i)) =
          fun i => ∑ ab : {x : ℕ × ℕ // x ∈ antidiagonal (j i)},
            TensorProduct.map (Φ₁.A i ab.1.1) (Φ₂.A i ab.1.2) := by
        ext i x
        rw [finsuppConv_apply, ← Finset.sum_attach (antidiagonal (j i))]
        simp [tmulHom]
      rw [hsum, piTensorProduct_map_sum]
      refine Finset.sum_congr rfl fun ab _ => hinter _ _ _ _
    rw [Finset.sum_congr rfl h1]
    have hsplit := sum_antidiagonalTuple_pi_antidiagonal d k (fun u v =>
      interchange (PiTensorProduct.map (fun i => Φ₁.A i (u i)) Y₁.t)
        (PiTensorProduct.map (fun i => Φ₂.A i (v i)) Y₂.t))
    rw [hsplit]
    refine Finset.sum_congr rfl fun kk _ => ?_
    dsimp [PolyFamily.coeff]
    rw [_root_.map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    symm
    rw [_root_.map_sum, LinearMap.sum_apply]
  refine ⟨Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff k]
    refine Finset.sum_eq_zero fun kk hkk => ?_
    have hkk_eq := mem_antidiagonal.mp hkk
    by_cases hk1 : kk.1 < h₁
    · rw [h1lt kk.1 hk1, _root_.map_zero, LinearMap.zero_apply]; rfl
    · have hk2 : kk.2 < h₂ := by omega
      rw [h2lt kk.2 hk2, _root_.map_zero]; rfl
  · rw [hcoeff (h₁ + h₂)]
    rw [← Finset.sum_subset (s₁ := {(h₁, h₂)}) (Finset.singleton_subset_iff.mpr
      (mem_antidiagonal.mpr rfl))]
    · rw [Finset.sum_singleton, h1eq, h2eq]; rfl
    · intro kk hkk hne
      have hkk_eq := mem_antidiagonal.mp hkk
      rw [Finset.mem_singleton] at hne
      by_cases hk1 : kk.1 < h₁
      · rw [h1lt kk.1 hk1, _root_.map_zero, LinearMap.zero_apply]
      · have hk2 : kk.2 < h₂ := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [h2lt kk.2 hk2, _root_.map_zero]

private lemma degeneratesOfOrder_kronPow {K : Type u} [Field K] {d : ℕ}
    {X Y : TensorObj K d} {h : ℕ} (hXY : DegeneratesOfOrder X Y h) (N : ℕ) :
    DegeneratesOfOrder (X.kronPow N) (Y.kronPow N) (h * N) := by
  induction N with
  | zero =>
    rw [Nat.mul_zero]
    exact degenerates_of_restrict ⟨fun _ => LinearMap.id, by
      show PiTensorProduct.map (fun _ => LinearMap.id) TensorObj.oneObj.t = TensorObj.oneObj.t
      rw [PiTensorProduct.map_id]; rfl⟩
  | succ n ih =>
    rw [TensorObj.kronPow, TensorObj.kronPow, Nat.mul_succ]
    exact (add_comm h (h * n)) ▸ degeneratesOfOrder_kron hXY ih

private lemma degeneratesOfOrder_le_choose_mul {K : Type u} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {X Y : TensorObj K d} {b : ℕ} (hXY : DegeneratesOfOrder X Y b) :
    TensorObj.Restrict X ((TensorObj.diagObj K d ((b + d - 1).choose (d - 1))).kron Y) := by
  obtain ⟨Φ, _, hbeq⟩ := hXY
  set q := (b + d - 1).choose (d - 1)
  have hcard : (Finset.Nat.antidiagonalTuple d b).card = q := card_antidiagonalTuple d b hd
  let xEquiv : Fin q ≃ {x : Fin d → ℕ // x ∈ Finset.Nat.antidiagonalTuple d b} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let f : ∀ i : Fin d, ((Fin q → K) ⊗[K] Y.V i) →ₗ[K] X.V i := fun i =>
    TensorProduct.lift
      { toFun := fun v => (∑ a : Fin q, v a • Φ.A i ((xEquiv a).1 i))
        map_add' := fun v₁ v₂ => by ext y; simp [Finset.sum_add_distrib, add_smul]
        map_smul' := fun c v => by ext y; simp [Finset.smul_sum, mul_smul] }
  refine ⟨f, ?_⟩
  have hf_single : ∀ (a : Fin q) (i : Fin d),
      (f i).comp (TensorProduct.mk K (Fin q → K) (Y.V i) (Pi.single a (1 : K))) =
        Φ.A i ((xEquiv a).1 i) := fun a i => by
    ext y; simp [f, Pi.single_apply]
  have hinter_sum : ∀ (a : Fin q) (t : PiTensorProduct K Y.V),
      PiTensorProduct.map f (interchange (tprod K (fun _ => (Pi.single a (1 : K) : Fin q → K))) t) =
        PiTensorProduct.map (fun i => Φ.A i ((xEquiv a).1 i)) t := fun a t => by
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      have hinc : interchange (tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K)))
          (tprod K v) = tprod K (fun i => (Pi.single a (1 : K) : Fin q → K) ⊗ₜ[K] v i) := by
        simp [interchange, interchangeOuter, interchangeInner]
      rw [_root_.map_smul, _root_.map_smul, hinc, PiTensorProduct.map_tprod]
      symm; rw [_root_.map_smul, PiTensorProduct.map_tprod]
      congr 2; funext i
      exact (LinearMap.congr_fun (hf_single a i) (v i)).symm
    | add x y ihx ihy => simp only [_root_.map_add, ihx, ihy]
  show PiTensorProduct.map f (interchange (TensorObj.diagObj K d q).t Y.t) = X.t
  have hsum_inter : interchange (∑ a : Fin q, tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t =
      ∑ a : Fin q, interchange (tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t := by
    rw [_root_.map_sum, LinearMap.sum_apply]
  change PiTensorProduct.map f (interchange
      (∑ a : Fin q, tprod K (fun _ : Fin d => (Pi.single a (1 : K) : Fin q → K))) Y.t) = X.t
  rw [hsum_inter, _root_.map_sum]
  simp_rw [hinter_sum]
  rw [← hbeq, PolyFamily.coeff, ← Finset.sum_attach (Finset.Nat.antidiagonalTuple d b)]
  exact Fintype.sum_equiv xEquiv _ _ fun _ => rfl

private lemma degenerates_of_weights {K : Type u} [Field K] {d : ℕ}
    {κ : Fin d → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (coeff : (∀ i, κ i) → K)
    (w : ∀ i : Fin d, κ i → ℤ)
    (hmin : ∀ idx : (∀ i, κ i), coeff idx ≠ 0 → (0 : ℤ) ≤ ∑ i : Fin d, w i (idx i)) :
    let V : Fin d → Type u := fun i => κ i → K
    let X₀ : TensorObj K d :=
      { V := V
        t := ∑ idx : (∀ i, κ i),
          if ∑ i : Fin d, w i (idx i) = 0 then
            coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i))
          else 0 }
    let Y : TensorObj K d :=
      { V := V
        t := ∑ idx : (∀ i, κ i),
          coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i)) }
    Degenerates X₀ Y := by
  intro V X₀ Y
  let M : Fin d → ℕ := fun i => ∑ x : κ i, (w i x).natAbs
  have hM_ge : ∀ (i : Fin d) (x : κ i), (0 : ℤ) ≤ (M i : ℤ) + w i x := fun i x => by
    have h1 : (w i x).natAbs ≤ M i :=
      Finset.single_le_sum (f := fun y => (w i y).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    have h2 : -(w i x).natAbs ≤ w i x := by omega
    omega
  let w' : ∀ i : Fin d, κ i → ℕ := fun i x => ((M i : ℤ) + w i x).toNat
  have hw'_coe : ∀ (i : Fin d) (x : κ i), (w' i x : ℤ) = (M i : ℤ) + w i x := fun i x =>
    Int.toNat_of_nonneg (hM_ge i x)
  let h₀ : ℕ := ∑ i : Fin d, M i
  have hsum_coe : ∀ idx : (∀ i, κ i),
      (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) + ∑ i : Fin d, w i (idx i) := fun idx => by
    push_cast [h₀]
    simp_rw [hw'_coe, Finset.sum_add_distrib]
  let E : ∀ (i : Fin d), κ i → V i →ₗ[K] V i := fun i x =>
    (LinearMap.proj x).smulRight (Pi.single x (1 : K))
  have hE_single : ∀ (i : Fin d) (x y : κ i),
      E i x (Pi.single y (1 : K) : V i) = if y = x then Pi.single x (1 : K) else 0 :=
    fun i x y => by
      change ((Pi.single y (1 : K) : κ i → K) x : K) • (Pi.single x (1 : K) : V i) = _
      rw [Pi.single_apply]
      split_ifs with h1 h2 h2
      · subst h1; simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
  let Φ : PolyFamily X₀ Y :=
    { A := fun i => ∑ x : κ i, Finsupp.single (w' i x) (E i x) }
  have hΦ_single : ∀ (i : Fin d) (n : ℕ) (y : κ i),
      Φ.A i n (Pi.single y (1 : K) : V i) =
        if w' i y = n then (Pi.single y (1 : K) : V i) else 0 := fun i n y => by
    dsimp only [Φ]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finsupp.single_apply]
      split_ifs with hn
      · rw [hE_single, if_pos rfl]
      · simp
    · intro x _ hxy
      rw [Finsupp.single_apply]
      split_ifs with hn
      · rw [hE_single, if_neg hxy.symm]
      · simp
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hcoeff_eq : ∀ k : ℕ,
      Φ.coeff k = ∑ idx : (∀ i, κ i),
        if ∑ i : Fin d, w' i (idx i) = k then
          coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i))
        else 0 := fun k => by
    dsimp only [PolyFamily.coeff]
    have hY : Y.t = ∑ idx : (∀ i, κ i),
        coeff idx • tprod K (fun i => (Pi.single (idx i) (1 : K) : V i)) := rfl
    rw [hY]
    simp_rw [_root_.map_sum, _root_.map_smul, PiTensorProduct.map_tprod, hΦ_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    let j_idx : Fin d → ℕ := fun i => w' i (idx i)
    by_cases hk : ∑ i : Fin d, w' i (idx i) = k
    · rw [if_pos hk]
      have hmem : j_idx ∈ Finset.Nat.antidiagonalTuple d k :=
        Finset.Nat.mem_antidiagonalTuple.mpr hk
      rw [Finset.sum_eq_single j_idx]
      · congr 1
        refine congrArg (PiTensorProduct.tprod K) (funext fun i => if_pos rfl)
      · intro j _ hj
        have hex : ∃ i : Fin d, j_idx i ≠ j i := by
          by_contra hall; push Not at hall; exact hj (funext hall).symm
        obtain ⟨i₀, hi₀⟩ := hex
        rw [(PiTensorProduct.tprod K).map_coord_zero i₀ (if_neg hi₀), smul_zero]
      · intro hnot; exact absurd hmem hnot
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_sum : ∑ i : Fin d, j i = k := Finset.Nat.mem_antidiagonalTuple.mp hj
      have hj_ne : j_idx ≠ j := fun h => hk (by simpa [j_idx, h] using hj_sum)
      have hex : ∃ i : Fin d, j_idx i ≠ j i := by
        by_contra hall; push Not at hall; exact hj_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [(PiTensorProduct.tprod K).map_coord_zero i₀ (if_neg hi₀), smul_zero]
  refine ⟨h₀, Φ, fun k hk => ?_, ?_⟩
  · rw [hcoeff_eq k]
    refine Finset.sum_eq_zero fun idx _ => ?_
    split_ifs with hsum
    · by_cases hc : coeff idx = 0
      · simp [hc]
      · have hge := hmin idx hc
        have hcoe := hsum_coe idx
        have hsumZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (k : ℤ) := by exact_mod_cast hsum
        omega
    · rfl
  · rw [hcoeff_eq h₀]
    change (∑ idx : (∀ i, κ i), if ∑ i : Fin d, w' i (idx i) = h₀ then _ else 0) =
      ∑ idx : (∀ i, κ i), if ∑ i : Fin d, w i (idx i) = 0 then _ else 0
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hiff : (∑ i : Fin d, w' i (idx i) = h₀) ↔ (∑ i : Fin d, w i (idx i) = 0) := by
      have hcoe := hsum_coe idx
      constructor <;> intro h
      · have hZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) := by exact_mod_cast h
        omega
      · have hZ : (∑ i : Fin d, w' i (idx i) : ℤ) = (h₀ : ℤ) := by omega
        exact_mod_cast hZ
    exact if_congr hiff rfl rfl

/-! ### 5. Multigraph Kronecker Powers, `lem_multigraph_mincut`, and `thm_B_5` -/

private lemma lm_sum_b5 {K : Type u} [Semiring K] {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (f : M →ₗ[K] N) {ι : Type*} (s : Finset ι) (g : ι → M) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  _root_.map_sum f g s

private lemma interchange_tprod_b5 {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (interchange (tprod K v)) (tprod K w) = _
  unfold interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

private lemma degenerates_restrict_left {K : Type u} [Field K] {d : ℕ} {X₀ X Y : TensorObj K d}
    (h0 : TensorObj.Restrict X₀ X) (h : Degenerates X Y) : Degenerates X₀ Y := by
  obtain ⟨f, hf⟩ := h0
  obtain ⟨a, Φ, hlt, ha⟩ := h
  let Ψ : PolyFamily X₀ Y :=
    { A := fun i => (Φ.A i).mapRange (fun g => (f i).comp g) (LinearMap.comp_zero _) }
  have hΨ_coeff : ∀ k : ℕ, Ψ.coeff k = PiTensorProduct.map f (Φ.coeff k) := fun k => by
    dsimp [PolyFamily.coeff, Ψ]
    rw [lm_sum_b5]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomp : (fun i => ((Φ.A i).mapRange (fun g => (f i).comp g) (LinearMap.comp_zero _)) (j i)) =
        (fun i => (f i).comp (Φ.A i (j i))) := funext fun i => Finsupp.mapRange_apply
    change PiTensorProduct.map (fun i => (f i).comp (Φ.A i (j i))) Y.t = _
    rw [PiTensorProduct.map_comp]; rfl
  refine ⟨a, Ψ, fun k hk => ?_, ?_⟩
  · rw [hΨ_coeff k, hlt k hk, LinearMap.map_zero]
  · rw [hΨ_coeff a, ha, hf]

private lemma degenerates_restrict_right {K : Type u} [Field K] {d : ℕ} {X Y₀ Y : TensorObj K d}
    (h : Degenerates X Y₀) (h0 : TensorObj.Restrict Y₀ Y) : Degenerates X Y := by
  obtain ⟨f, hf⟩ := h0
  obtain ⟨a, Φ, hlt, ha⟩ := h
  let Ψ : PolyFamily X Y :=
    { A := fun i => (Φ.A i).mapRange (fun g => g.comp (f i)) (LinearMap.zero_comp _) }
  have hΨ_coeff : ∀ k : ℕ, Ψ.coeff k = Φ.coeff k := fun k => by
    dsimp [PolyFamily.coeff, Ψ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomp : (fun i => ((Φ.A i).mapRange (fun g => g.comp (f i)) (LinearMap.zero_comp _)) (j i)) =
        (fun i => (Φ.A i (j i)).comp (f i)) := funext fun i => Finsupp.mapRange_apply
    change PiTensorProduct.map (fun i => (Φ.A i (j i)).comp (f i)) Y.t = _
    rw [PiTensorProduct.map_comp]
    change PiTensorProduct.map (fun i => Φ.A i (j i)) (PiTensorProduct.map f Y.t) = _
    rw [hf]
  exact ⟨a, Ψ, fun k hk => (hΨ_coeff k).trans (hlt k hk), (hΨ_coeff a).trans ha⟩

private lemma multigraphObj_kron_restrict (K : Type u) [Field K] {k m : ℕ}
    (H : LooplessMultigraph k m) {a b : ℕ} :
    TensorObj.Restrict (multigraphObj K H (a * b))
      ((multigraphObj K H a).kron (multigraphObj K H b)) := by
  let eV (v : Fin k) : (IncEdge H v → Fin (a * b)) ≃ (IncEdge H v → Fin a) × (IncEdge H v → Fin b) :=
    { toFun := fun f => (fun e => (finProdFinEquiv.symm (f e)).1,
        fun e => (finProdFinEquiv.symm (f e)).2)
      invFun := fun ⟨f₁, f₂⟩ e => finProdFinEquiv (f₁ e, f₂ e)
      left_inv := fun f => funext fun e => finProdFinEquiv.apply_symm_apply (f e)
      right_inv := fun ⟨f₁, f₂⟩ => Prod.ext
        (funext fun e => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _))
        (funext fun e => congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)) }
  let L : ∀ v : Fin k, ((multigraphObj K H a).V v ⊗[K] (multigraphObj K H b).V v) →ₗ[K]
      (multigraphObj K H (a * b)).V v := fun v =>
    TensorProduct.lift
      { toFun := fun g₁ =>
          { toFun := fun g₂ f => g₁ (eV v f).1 * g₂ (eV v f).2
            map_add' := fun x y => funext fun f => mul_add _ _ _
            map_smul' := fun r x => funext fun f => by
              change g₁ (eV v f).1 * (r * x (eV v f).2) = r * (g₁ (eV v f).1 * x (eV v f).2)
              ring }
        map_add' := fun x y => LinearMap.ext fun g₂ => funext fun f => add_mul _ _ _
        map_smul' := fun r x => LinearMap.ext fun g₂ => funext fun f => by
          change (r * x (eV v f).1) * g₂ (eV v f).2 = r * (x (eV v f).1 * g₂ (eV v f).2)
          ring }
  refine ⟨L, ?_⟩
  change PiTensorProduct.map L (interchange (multigraphObj K H a).t (multigraphObj K H b).t) =
    (multigraphObj K H (a * b)).t
  have hma : (multigraphObj K H a).t = ∑ lam : Fin m → Fin a,
      tprod K (s := (multigraphObj K H a).V)
        (fun v => (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (multigraphObj K H a).V v)) := rfl
  have hmb : (multigraphObj K H b).t = ∑ lam : Fin m → Fin b,
      tprod K (s := (multigraphObj K H b).V)
        (fun v => (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (multigraphObj K H b).V v)) := rfl
  have hmab : (multigraphObj K H (a * b)).t = ∑ lam : Fin m → Fin (a * b),
      tprod K (s := (multigraphObj K H (a * b)).V)
        (fun v => (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (multigraphObj K H (a * b)).V v)) := rfl
  erw [hma, hmb, hmab]
  have hinter :
      interchange (∑ lam₁ : Fin m → Fin a, tprod K (s := (multigraphObj K H a).V) (fun v =>
          (Pi.single (fun e : IncEdge H v => lam₁ e.1) (1 : K) : (multigraphObj K H a).V v)))
        (∑ lam₂ : Fin m → Fin b, tprod K (s := (multigraphObj K H b).V) (fun v =>
          (Pi.single (fun e : IncEdge H v => lam₂ e.1) (1 : K) : (multigraphObj K H b).V v))) =
      ∑ p : (Fin m → Fin a) × (Fin m → Fin b), tprod K (fun v =>
        (Pi.single (fun e : IncEdge H v => p.1 e.1) (1 : K) : (multigraphObj K H a).V v) ⊗ₜ[K]
        (Pi.single (fun e : IncEdge H v => p.2 e.1) (1 : K) : (multigraphObj K H b).V v)) := by
    conv_lhs => arg 1; erw [lm_sum_b5]
    rw [LinearMap.sum_apply]
    simp_rw [lm_sum_b5]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    exact interchange_tprod_b5 _ _
  erw [hinter, lm_sum_b5]
  let eLam : (Fin m → Fin a) × (Fin m → Fin b) ≃ (Fin m → Fin (a * b)) :=
    { toFun := fun ⟨l₁, l₂⟩ e => finProdFinEquiv (l₁ e, l₂ e)
      invFun := fun l => (fun e => (finProdFinEquiv.symm (l e)).1,
        fun e => (finProdFinEquiv.symm (l e)).2)
      left_inv := fun ⟨l₁, l₂⟩ => Prod.ext
        (funext fun e => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _))
        (funext fun e => congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _))
      right_inv := fun l => funext fun e => finProdFinEquiv.apply_symm_apply (l e) }
  refine Fintype.sum_equiv eLam _ _ fun ⟨l₁, l₂⟩ => ?_
  erw [PiTensorProduct.map_tprod]
  congr 1; funext v; funext f
  change (Pi.single (fun e : IncEdge H v => l₁ e.1) (1 : K) : (IncEdge H v → Fin a) → K) (eV v f).1 *
      (Pi.single (fun e : IncEdge H v => l₂ e.1) (1 : K) : (IncEdge H v → Fin b) → K) (eV v f).2 =
    (Pi.single (fun e : IncEdge H v => eLam (l₁, l₂) e.1) (1 : K) :
      (IncEdge H v → Fin (a * b)) → K) f
  by_cases hf : f = (fun e : IncEdge H v => eLam (l₁, l₂) e.1)
  · subst hf
    have h1 : (eV v fun e => eLam (l₁, l₂) e.1).1 = fun e => l₁ e.1 := funext fun e =>
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
    have h2 : (eV v fun e => eLam (l₁, l₂) e.1).2 = fun e => l₂ e.1 := funext fun e =>
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
    rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne hf]
    have hne : eV v f ≠ (fun e : IncEdge H v => l₁ e.1, fun e : IncEdge H v => l₂ e.1) := fun heq => by
      apply hf; funext e
      have h1 := congrArg (fun p : (IncEdge H v → Fin a) × (IncEdge H v → Fin b) => finProdFinEquiv (p.1 e, p.2 e)) heq
      change finProdFinEquiv ((finProdFinEquiv.symm (f e)).1, (finProdFinEquiv.symm (f e)).2) = _ at h1
      rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at h1
    rcases ne_or_eq (eV v f).1 (fun e : IncEdge H v => l₁ e.1) with h1 | h1
    · rw [Pi.single_eq_of_ne h1, zero_mul]
    · have h2 : (eV v f).2 ≠ fun e : IncEdge H v => l₂ e.1 := fun h2 => hne (Prod.ext h1 h2)
      rw [Pi.single_eq_of_ne h2, mul_zero]

private lemma multigraphObj_pow_restrict (K : Type u) [Field K] {k m : ℕ}
    (H : LooplessMultigraph k m) (s : ℕ) :
    TensorObj.Restrict (multigraphObj K H (2 ^ s)) ((multigraphObj K H 2).kronPow s) := by
  induction s with
  | zero =>
    rw [pow_zero, TensorObj.kronPow]
    let f : ∀ v : Fin k, (TensorObj.oneObj (K := K) (d := k)).V v →ₗ[K] (multigraphObj K H 1).V v :=
      fun _ => { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine ⟨f, ?_⟩
    change PiTensorProduct.map f (tprod K (s := (TensorObj.oneObj (K := K) (d := k)).V) (fun _ => (1 : K))) =
      ∑ lam : Fin m → Fin 1, tprod K (s := (multigraphObj K H 1).V) (fun v =>
        (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (multigraphObj K H 1).V v))
    erw [PiTensorProduct.map_tprod]
    rw [Fintype.sum_eq_single (fun _ : Fin m => (0 : Fin 1)) (fun lam h =>
      absurd (funext fun e => Fin.fin_one_eq_zero (lam e)) h)]
    congr 1; funext v; funext x
    have hx : x = fun _ : IncEdge H v => (0 : Fin 1) :=
      funext fun e => Fin.fin_one_eq_zero (x e)
    rw [hx]
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    change (1 : K) = (Pi.single (fun _ : IncEdge H v => (0 : Fin 1)) (1 : K) :
      (IncEdge H v → Fin 1) → K) (fun _ => 0)
    rw [Pi.single_eq_same]
  | succ s ih =>
    rw [pow_succ', TensorObj.kronPow]
    exact restrict_trans (multigraphObj_kron_restrict K H) (restrict_kron (restrict_refl _) ih)

private lemma choose_le_add_one_pow : ∀ (m r : ℕ), m.choose r ≤ (m + 1) ^ r
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | m + 1, r + 1 => by
    rw [Nat.choose_succ_succ]
    calc m.choose r + m.choose (r + 1)
        ≤ (m + 1) ^ r + (m + 1) ^ (r + 1) :=
          Nat.add_le_add (choose_le_add_one_pow m r) (choose_le_add_one_pow m (r + 1))
      _ = (m + 1) ^ r * (m + 2) := by rw [pow_succ]; ring
      _ ≤ (m + 2) ^ r * (m + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)
      _ = (m + 2) ^ (r + 1) := (pow_succ _ _).symm

private lemma one_le_tensorSubrankObj_multigraph (K : Type u) [Field K] {k m : ℕ}
    (hk : 2 ≤ k) (H : LooplessMultigraph k m) :
    1 ≤ Supplement.tensorSubrankObj hk ((multigraphObj K H 2).kronPow 1) := by
  rw [le_tensorSubrankObj_iff hk]
  have hrest1 : TensorObj.Restrict (TensorObj.diagObj K k 1) (multigraphObj K H 2) := by
    let g : ∀ v : Fin k, (multigraphObj K H 2).V v →ₗ[K] (TensorObj.diagObj K k 1).V v := fun _ =>
      { toFun := fun φ _ => φ (fun _ => 0), map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
    refine ⟨g, ?_⟩
    change PiTensorProduct.map g (∑ lam : Fin m → Fin 2, tprod K (s := (multigraphObj K H 2).V) (fun v =>
        (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (multigraphObj K H 2).V v))) =
      (TensorObj.diagObj K k 1).t
    erw [lm_sum_b5]
    rw [← Finset.sum_subset (s₁ := {fun _ => (0 : Fin 2)}) (Finset.singleton_subset_iff.mpr (Finset.mem_univ _))]
    · rw [Finset.sum_singleton]; erw [PiTensorProduct.map_tprod]
      have hdiag : (TensorObj.diagObj K k 1).t =
          tprod K (s := (TensorObj.diagObj K k 1).V)
            (fun _ => (Pi.single (0 : Fin 1) (1 : K) : (TensorObj.diagObj K k 1).V _)) :=
        Fin.sum_univ_one (fun j => tprod K (s := (TensorObj.diagObj K k 1).V)
          (fun _ => (Pi.single j (1 : K) : (TensorObj.diagObj K k 1).V _)))
      rw [hdiag]; congr 1; funext v; funext i; rw [Fin.fin_one_eq_zero i]
      change (Pi.single (fun _ : IncEdge H v => (0 : Fin 2)) (1 : K) : (IncEdge H v → Fin 2) → K)
          (fun _ => 0) = 1
      simp
    · intro lam _ hne
      rw [Finset.mem_singleton] at hne
      have hex : ∃ e : Fin m, lam e ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨e, he⟩ := hex
      erw [PiTensorProduct.map_tprod]
      refine (PiTensorProduct.tprod K).map_coord_zero (H.src e) ?_
      funext _
      change (Pi.single (fun e' : IncEdge H (H.src e) => lam e'.1) (1 : K) :
          (IncEdge H (H.src e) → Fin 2) → K) (fun _ => 0) = 0
      rw [Pi.single_eq_of_ne]
      intro h
      exact he (congrFun h ⟨e, .inl rfl⟩).symm
  exact restrict_trans hrest1 (by rw [TensorObj.kronPow]; exact kron_one_restrict _)

private lemma multigraph_htN_tendsto (a k q : ℕ) (hk : 1 ≤ k) (hq2 : 2 ≤ q) :
    let h_N (N : ℕ) : ℕ := (a * N + k - 1).choose (k - 1)
    let t_N (N : ℕ) : ℕ := Nat.log q (h_N N) + 1
    Filter.Tendsto (fun N : ℕ => (t_N N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  intro h_N t_N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let maj (N : ℕ) : ℝ :=
    (1 / (N : ℝ)) + ((k - 1 : ℕ) : ℝ) / Real.log 2 *
      (Real.log ((a + k + 1 : ℕ) : ℝ) / (N : ℝ) + 2 * (Real.sqrt (N : ℝ))⁻¹)
  have hmaj_tend : Filter.Tendsto maj Filter.atTop
      (nhds (0 + ((k - 1 : ℕ) : ℝ) / Real.log 2 * (0 + 2 * 0))) := by
    refine Filter.Tendsto.add (by simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Filter.Tendsto.const_mul _ (Filter.Tendsto.add ?_ ?_))
    · simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    · refine Filter.Tendsto.const_mul 2 (tendsto_inv_atTop_zero.comp ?_)
      exact Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨Nat.ceil (max 0 b ^ 2), fun N hN' => by
          by_cases hb : b ≤ 0
          · exact hb.trans (Real.sqrt_nonneg _)
          · push Not at hb
            have hle : b ^ 2 ≤ (N : ℝ) := by
              calc b ^ 2 = (max 0 b) ^ 2 := by rw [max_eq_right hb.le]
                _ ≤ (Nat.ceil ((max 0 b) ^ 2) : ℝ) := Nat.le_ceil _
                _ ≤ (N : ℝ) := by exact_mod_cast hN'
            simpa [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt hle⟩
  simp only [mul_zero, add_zero] at hmaj_tend
  refine squeeze_zero'
    ((Filter.eventually_ge_atTop 1).mono fun N _ => by positivity) ?_ hmaj_tend
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hhN_pos : 1 ≤ h_N N := Nat.choose_pos (by omega)
  have hhN_ne : h_N N ≠ 0 := by omega
  have hlogq_le : (Nat.log q (h_N N) : ℝ) * Real.log 2 ≤ Real.log (h_N N : ℝ) := by
    have hpow_le : 2 ^ Nat.log q (h_N N) ≤ h_N N :=
      (Nat.pow_le_pow_left hq2 _).trans (Nat.pow_log_le_self q hhN_ne)
    have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hpow_le :
      ((2 ^ Nat.log q (h_N N) : ℕ) : ℝ) ≤ (h_N N : ℝ))
    simpa [Real.log_pow] using h1
  have hhN_bound : h_N N ≤ ((a + k + 1) * N) ^ (k - 1) := by
    refine (choose_le_add_one_pow (a * N + k - 1) (k - 1)).trans
      (Nat.pow_le_pow_left ?_ (k - 1))
    calc a * N + k - 1 + 1 = a * N + k := by omega
      _ ≤ a * N + (k + 1) * N := by nlinarith
      _ = (a + k + 1) * N := by ring
  have hlog_N : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
    calc Real.log (N : ℝ) = Real.log ((Real.sqrt (N : ℝ)) ^ 2) := by
          rw [Real.sq_sqrt hNR_pos.le]
      _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * (Real.sqrt (N : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hsq_pos) (by positivity)
      _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
  have hlog_hN : Real.log (h_N N : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ)) := by
    have hp1 : (0 : ℝ) < (h_N N : ℝ) := by exact_mod_cast hhN_pos
    have hp2 : (0 : ℝ) < ((a + k + 1 : ℕ) : ℝ) := by positivity
    calc Real.log (h_N N : ℝ)
        ≤ Real.log ((((a + k + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (k - 1)) :=
          Real.log_le_log hp1 (by exact_mod_cast hhN_bound)
      _ = ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + Real.log (N : ℝ)) := by
          rw [Real.log_pow, Real.log_mul hp2.ne' hNR_pos.ne']
      _ ≤ ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have htN_le : (t_N N : ℝ) ≤ 1 + Real.log (h_N N : ℝ) / Real.log 2 := by
    dsimp [t_N]; push_cast; rw [add_comm]; gcongr; rwa [le_div_iff₀ hlog2_pos]
  have hsq_div : Real.sqrt (N : ℝ) / (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
    have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR_pos).ne'
    field_simp [hNR_pos.ne', hsq_ne]; exact Real.sq_sqrt hNR_pos.le
  calc (t_N N : ℝ) / (N : ℝ)
      ≤ (1 + (((k - 1 : ℕ) : ℝ) *
          (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ))) / Real.log 2) /
          (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hNR_pos.le
        exact htN_le.trans (add_le_add_right
          (div_le_div_of_nonneg_right hlog_hN hlog2_pos.le) 1)
    _ = maj N := by
        dsimp [maj]
        have h1 : (Real.sqrt (N : ℝ) / (N : ℝ)) = (Real.sqrt (N : ℝ))⁻¹ := hsq_div
        rw [← h1]; field_simp [hNR_pos.ne', hlog2_pos.ne']
private lemma multigraphObj_le_log (K : Type u) [Field K] {k m : ℕ} (hk : 2 ≤ k)
    (H : LooplessMultigraph k m) :
    (multigraphMinCut hk H : ℝ) ≤
      Real.logb 2 (Supplement.tensorAsymptoticSubrank hk (multigraphObj K H 2)) := by
  set ℓ := multigraphMinCut hk H
  have h1_sub : 1 ≤ Supplement.tensorSubrankObj hk ((multigraphObj K H 2).kronPow 1) :=
    one_le_tensorSubrankObj_multigraph K hk H
  have haQ_pos : 1 ≤ Supplement.tensorAsymptoticSubrank hk (multigraphObj K H 2) := by
    have hcast : (1 : ℝ) ≤ (Supplement.tensorSubrankObj hk ((multigraphObj K H 2).kronPow 1) : ℝ) := by
      exact_mod_cast h1_sub
    have h1 := rpow_tensorSubrankObj_le_asymptoticSubrank hk (multigraphObj K H 2) le_rfl
    norm_num at h1
    exact hcast.trans h1
  by_cases hconn : H.Connected
  · by_cases hk3 : 3 ≤ k
    · obtain ⟨hd1, c, hc⟩ := lem_integral_orthogonal hk3 H hconn
      let d := m - ℓ
      set B_bound : ℕ := max 1 (Finset.univ.sup fun j : Fin d => ∑ e : Fin m, (c e j).natAbs)
      set C_const : ℕ := (2 * B_bound + 1) ^ d
      have hC_pos : 1 ≤ C_const := Nat.one_le_pow d _ (by omega)
      have hs_bound : ∀ s : ℕ, 1 ≤ s →
          (2 : ℝ) ^ ℓ * ((C_const : ℝ)⁻¹) ^ ((s : ℝ)⁻¹) ≤
            Supplement.tensorAsymptoticSubrank hk (multigraphObj K H 2) := by
        intro s hs1
        set q : ℕ := 2 ^ s
        have hq2 : 2 ≤ q := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ s := Nat.pow_le_pow_right zero_lt_two hs1
        have hq_pos : 0 < q := by omega
        let Φ (lam : Fin m → Fin q) : Fin d → ℤ :=
          fun j => ∑ e : Fin m, ((lam e).1 : ℤ) * c e j
        let I_box : Finset ℤ := Finset.Icc (-((B_bound * q : ℕ) : ℤ)) ((B_bound * q : ℕ) : ℤ)
        let Box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => I_box
        have hBox_ne : Box.Nonempty := by
          refine ⟨fun _ => 0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ?_⟩
          have hnn : (0 : ℤ) ≤ ((B_bound * q : ℕ) : ℤ) := by positivity
          exact ⟨by linarith, hnn⟩
        have hΦ_mem : ∀ lam : Fin m → Fin q, Φ lam ∈ Box := fun lam => by
          refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
          have hsum_abs : |Φ lam j| ≤ ((B_bound * q : ℕ) : ℤ) := by
            calc |∑ e : Fin m, ((lam e).1 : ℤ) * c e j|
                ≤ ∑ e : Fin m, |((lam e).1 : ℤ) * c e j| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ e : Fin m, ((lam e).1 : ℤ) * ((c e j).natAbs : ℤ) :=
                  Finset.sum_congr rfl fun e _ => by
                    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Int.abs_eq_natAbs]
              _ ≤ ∑ e : Fin m, (q : ℤ) * ((c e j).natAbs : ℤ) :=
                  Finset.sum_le_sum fun e _ =>
                    mul_le_mul_of_nonneg_right (by exact_mod_cast (lam e).2.le) (Nat.cast_nonneg _)
              _ = (q : ℤ) * ((∑ e : Fin m, (c e j).natAbs : ℕ) : ℤ) := by
                  rw [← Finset.mul_sum, Nat.cast_sum]
              _ ≤ (q : ℤ) * (B_bound : ℤ) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
                  have hsup : (∑ e : Fin m, (c e j).natAbs) ≤ B_bound :=
                    (Finset.le_sup (f := fun j' : Fin d => ∑ e : Fin m, (c e j').natAbs)
                      (Finset.mem_univ j)).trans (le_max_right _ _)
                  exact_mod_cast hsup
              _ = ((B_bound * q : ℕ) : ℤ) := by push_cast; ring
          exact abs_le.mp hsum_abs
        have hBox_card : Box.card ≤ C_const * q ^ d := by
          have hI : I_box.card = 2 * (B_bound * q) + 1 := by
            dsimp [I_box]; rw [Int.card_Icc]
            have : (0 : ℤ) ≤ 2 * ((B_bound * q : ℕ) : ℤ) + 1 := by positivity
            omega
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, hI, ← mul_pow]
          exact Nat.pow_le_pow_left (by nlinarith) d
        obtain ⟨g, _, hg_max⟩ := Finset.exists_mem_eq_sup' hBox_ne
          (fun g' => (Finset.univ.filter fun lam : Fin m → Fin q => Φ lam = g').card)
        let F_g : Finset (Fin m → Fin q) := Finset.univ.filter fun lam => Φ lam = g
        set R : ℕ := F_g.card
        have hqm_le : q ^ m ≤ C_const * q ^ d * R := by
          have hpart := Finset.card_eq_sum_card_fiberwise
            (f := Φ) (s := Finset.univ) (t := Box) (fun lam _ => hΦ_mem lam)
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
            Fintype.card_fin] at hpart
          calc q ^ m = ∑ g' ∈ Box, (Finset.univ.filter fun lam => Φ lam = g').card := hpart
            _ ≤ ∑ _ ∈ Box, R := Finset.sum_le_sum fun g' hg' =>
                (Finset.le_sup'
                  (fun g'' => (Finset.univ.filter fun lam : Fin m → Fin q => Φ lam = g'').card)
                  hg').trans_eq hg_max
            _ = Box.card * R := by simp
            _ ≤ C_const * q ^ d * R := Nat.mul_le_mul_right R hBox_card
        have hR_pos : 1 ≤ R := by
          by_contra hR0
          have h0 : R = 0 := by omega
          rw [h0, mul_zero] at hqm_le
          have : 1 ≤ q ^ m := Nat.one_le_pow m q hq_pos
          omega
        let κ : Fin k → Type := fun v => IncEdge H v → Fin q
        let v_zero : Fin k := ⟨0, by omega⟩
        let w_wt (v : Fin k) (loc : IncEdge H v → Fin q) : ℤ :=
          (if v = v_zero then dotProduct g g else 0) +
          (∑ e : IncEdge H v,
            if H.src e.1 = v then
              dotProduct (c e.1) (c e.1) * ((loc e).1 : ℤ) ^ 2 -
                2 * dotProduct g (c e.1) * ((loc e).1 : ℤ)
            else 0) +
          (∑ p : IncEdge H v × IncEdge H v,
            if p.1.1 < p.2.1 ∧
                (∀ u : Fin k, H.Incident p.1.1 u → H.Incident p.2.1 u → v ≤ u) then
              2 * dotProduct (c p.1.1) (c p.2.1) * ((loc p.1).1 : ℤ) * ((loc p.2).1 : ℤ)
            else 0)
        let coeff_H (idx : ∀ v : Fin k, IncEdge H v → Fin q) : K :=
          if ∀ (e : Fin m), idx (H.src e) ⟨e, .inl rfl⟩ = idx (H.dst e) ⟨e, .inr rfl⟩ then 1 else 0
        have hw_sum_eq : ∀ idx : (∀ v : Fin k, IncEdge H v → Fin q),
            (∀ (e : Fin m), idx (H.src e) ⟨e, .inl rfl⟩ = idx (H.dst e) ⟨e, .inr rfl⟩) →
            let lam : Fin m → Fin q := fun e => idx (H.src e) ⟨e, .inl rfl⟩
            ∑ v : Fin k, w_wt v (idx v) = dotProduct (Φ lam - g) (Φ lam - g) := by
          intro idx hcons lam
          have hloc_lam : ∀ (v : Fin k) (e : IncEdge H v), idx v e = lam e.1 := by
            rintro v ⟨e, rfl | rfl⟩
            · rfl
            · exact (hcons e).symm
          dsimp only [w_wt]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hpart1 : (∑ v : Fin k, if v = v_zero then dotProduct g g else 0) = dotProduct g g :=
            by simp
          have hpart2 : (∑ v : Fin k, ∑ e : IncEdge H v,
              if H.src e.1 = v then
                dotProduct (c e.1) (c e.1) * ((idx v e).1 : ℤ) ^ 2 -
                  2 * dotProduct g (c e.1) * ((idx v e).1 : ℤ)
              else 0) =
              ∑ e : Fin m, (dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
                2 * dotProduct g (c e) * ((lam e).1 : ℤ)) := by
            have hrewrite_v : ∀ v : Fin k,
                (∑ e : IncEdge H v,
                  if H.src e.1 = v then
                    dotProduct (c e.1) (c e.1) * ((idx v e).1 : ℤ) ^ 2 -
                      2 * dotProduct g (c e.1) * ((idx v e).1 : ℤ)
                  else 0) =
                ∑ e : Fin m, if H.src e = v then
                  dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
                    2 * dotProduct g (c e) * ((lam e).1 : ℤ)
                else 0 := fun v => by
              simp_rw [hloc_lam v]
              let emb : IncEdge H v ↪ Fin m := Function.Embedding.subtype _
              have hmap : (∑ e : IncEdge H v,
                  if H.src e.1 = v then
                    dotProduct (c e.1) (c e.1) * ((lam e.1).1 : ℤ) ^ 2 -
                      2 * dotProduct g (c e.1) * ((lam e.1).1 : ℤ)
                  else 0) =
                  ∑ e ∈ (Finset.univ : Finset (IncEdge H v)).map emb,
                    if H.src e = v then
                      dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
                        2 * dotProduct g (c e) * ((lam e).1 : ℤ)
                    else 0 :=
                (Finset.sum_map Finset.univ emb fun e =>
                  if H.src e = v then
                    dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
                      2 * dotProduct g (c e) * ((lam e).1 : ℤ)
                  else 0).symm
              rw [hmap]
              refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
              have hnsrc : H.src e ≠ v := fun h => hnot (Finset.mem_map.mpr
                ⟨⟨e, .inl h.symm⟩, Finset.mem_univ _, rfl⟩)
              simp [hnsrc]
            simp_rw [hrewrite_v]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => by simp
          have hpart3 : (∑ v : Fin k, ∑ p : IncEdge H v × IncEdge H v,
              if p.1.1 < p.2.1 ∧
                  (∀ u : Fin k, H.Incident p.1.1 u → H.Incident p.2.1 u → v ≤ u) then
                2 * dotProduct (c p.1.1) (c p.2.1) * ((idx v p.1).1 : ℤ) *
                  ((idx v p.2).1 : ℤ)
              else 0) =
              ∑ p : Fin m × Fin m,
                if p.1 < p.2 then
                  2 * dotProduct (c p.1) (c p.2) * ((lam p.1).1 : ℤ) * ((lam p.2).1 : ℤ)
                else 0 := by
            have hrewrite_v : ∀ v : Fin k,
                (∑ p : IncEdge H v × IncEdge H v,
                  if p.1.1 < p.2.1 ∧
                      (∀ u : Fin k, H.Incident p.1.1 u → H.Incident p.2.1 u → v ≤ u) then
                    2 * dotProduct (c p.1.1) (c p.2.1) * ((idx v p.1).1 : ℤ) *
                      ((idx v p.2).1 : ℤ)
                  else 0) =
                ∑ q : Fin m × Fin m,
                  if H.Incident q.1 v ∧ H.Incident q.2 v ∧ q.1 < q.2 ∧
                      (∀ u : Fin k, H.Incident q.1 u → H.Incident q.2 u → v ≤ u) then
                    2 * dotProduct (c q.1) (c q.2) * ((lam q.1).1 : ℤ) * ((lam q.2).1 : ℤ)
                  else 0 := fun v => by
              simp_rw [hloc_lam v]
              let embP : (IncEdge H v × IncEdge H v) ↪ (Fin m × Fin m) :=
                ⟨fun p => (p.1.1, p.2.1),
                 fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1)
                   (Subtype.ext (Prod.mk.inj h).2)⟩
              have hmap : (∑ p : IncEdge H v × IncEdge H v,
                  if p.1.1 < p.2.1 ∧
                      (∀ u : Fin k, H.Incident p.1.1 u → H.Incident p.2.1 u → v ≤ u) then
                    2 * dotProduct (c p.1.1) (c p.2.1) * ((lam p.1.1).1 : ℤ) *
                      ((lam p.2.1).1 : ℤ)
                  else 0) =
                  ∑ q ∈ (Finset.univ : Finset (IncEdge H v × IncEdge H v)).map embP,
                    if q.1 < q.2 ∧
                        (∀ u : Fin k, H.Incident q.1 u → H.Incident q.2 u → v ≤ u) then
                      2 * dotProduct (c q.1) (c q.2) * ((lam q.1).1 : ℤ) * ((lam q.2).1 : ℤ)
                    else 0 :=
                (Finset.sum_map Finset.univ embP fun q =>
                  if q.1 < q.2 ∧
                      (∀ u : Fin k, H.Incident q.1 u → H.Incident q.2 u → v ≤ u) then
                    2 * dotProduct (c q.1) (c q.2) * ((lam q.1).1 : ℤ) * ((lam q.2).1 : ℤ)
                  else 0).symm
              rw [hmap]
              refine (Finset.sum_congr rfl fun q hq => ?_).trans
                (Finset.sum_subset (Finset.subset_univ _) fun q _ hnot => ?_)
              · obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_map.mp hq
                have h1 : (embP (a, b)).1 = a.1 := rfl
                have h2 : (embP (a, b)).2 = b.1 := rfl
                simp [h1, h2, a.2, b.2]
              · rw [if_neg]
                rintro ⟨hq1, hq2, _, _⟩
                exact hnot (Finset.mem_map.mpr
                  ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), Finset.mem_univ _, rfl⟩)
            simp_rw [hrewrite_v]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ⟨e, f⟩ _ => ?_
            by_cases hef : e < f
            · by_cases hadj : (lineGraph H).Adj e f
              · obtain ⟨_, u₀, hu₀e, hu₀f⟩ := hadj
                let S_com := Finset.univ.filter fun u : Fin k => H.Incident e u ∧ H.Incident f u
                have hS_ne : S_com.Nonempty :=
                  ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀e, hu₀f⟩⟩
                let v_min := S_com.min' hS_ne
                have hv_mem := Finset.min'_mem S_com hS_ne
                obtain ⟨_, hve, hvf⟩ := Finset.mem_filter.mp hv_mem
                rw [Finset.sum_eq_single v_min]
                · rw [if_pos ⟨hve, hvf, hef, fun u hue huf =>
                    Finset.min'_le S_com u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hue, huf⟩)⟩,
                    if_pos hef]
                · intro v _ hv_ne
                  rw [if_neg]
                  rintro ⟨h1, h2, _, hmin⟩
                  have hle1 : v ≤ v_min := hmin v_min hve hvf
                  have hle2 : v_min ≤ v :=
                    Finset.min'_le S_com v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1, h2⟩)
                  exact hv_ne (le_antisymm hle1 hle2)
                · intro h; exact absurd (Finset.mem_univ v_min) h
              · dsimp only
                rw [if_pos hef, hc.1 hef.ne hadj, mul_zero, zero_mul, zero_mul]
                exact Finset.sum_eq_zero fun v _ => by
                  rw [if_neg]; rintro ⟨h1, h2, _, _⟩; exact hadj ⟨hef.ne, v, h1, h2⟩
            · rw [if_neg hef]
              exact Finset.sum_eq_zero fun v _ => by simp [hef]
          rw [hpart1, hpart2, hpart3]
          have hoff_sym : (∑ p : Fin m × Fin m,
              if p.1 < p.2 then
                2 * dotProduct (c p.1) (c p.2) * ((lam p.1).1 : ℤ) * ((lam p.2).1 : ℤ)
              else 0) =
              ∑ e : Fin m, ∑ f : Fin m,
                if e = f then 0
                else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) := by
            rw [← Finset.univ_product_univ, Finset.sum_product]
            have hsplit_ef : ∀ e f : Fin m,
                (if e = f then (0 : ℤ)
                 else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
                (if e < f then dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) else 0) +
                (if f < e then dotProduct (c f) (c e) * ((lam f).1 : ℤ) * ((lam e).1 : ℤ) else 0) :=
              fun e f => by
                rcases lt_trichotomy e f with hlt | rfl | hgt
                · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
                · simp
                · simp [hgt, hgt.ne', not_lt.mpr hgt.le, dotProduct_comm (c e) (c f)]; ring
            simp_rw [hsplit_ef, Finset.sum_add_distrib]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun e f => if f < e then _ else 0)]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ => ?_
            split_ifs <;> ring
          rw [hoff_sym]
          have hcombine : (∑ e : Fin m, (dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
              2 * dotProduct g (c e) * ((lam e).1 : ℤ))) +
              (∑ e : Fin m, ∑ f : Fin m,
                if e = f then 0
                else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
              (∑ e : Fin m, ∑ f : Fin m,
                dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) -
              2 * ∑ e : Fin m, dotProduct g (c e) * ((lam e).1 : ℤ) := by
            rw [Finset.sum_sub_distrib]
            have hadd_diag : ∀ e : Fin m,
                dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 +
                (∑ f : Fin m, if e = f then 0
                  else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
                ∑ f : Fin m, dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) :=
                  fun e => by
              rw [← Finset.add_sum_erase Finset.univ
                (fun f => dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ))
                (Finset.mem_univ e),
                ← Finset.add_sum_erase Finset.univ (fun f => if e = f then _ else _)
                  (Finset.mem_univ e)]
              simp only [↓reduceIte, zero_add, sq]
              congr 1; · ring
              · exact Finset.sum_congr rfl fun f hf => by
                  rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hf))]
            have h1 : (∑ e : Fin m, dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2) +
                (∑ e : Fin m, ∑ f : Fin m, if e = f then 0
                  else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
                ∑ e : Fin m, ∑ f : Fin m,
                  dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun e _ => hadd_diag e
            rw [Finset.mul_sum]
            simp_rw [mul_assoc] at *
            linarith
          rw [add_assoc, hcombine]
          simp only [dotProduct, Φ, Pi.sub_apply]
          have hquad_d : ∀ j : Fin d,
              (∑ e : Fin m, ((lam e).1 : ℤ) * c e j - g j) *
                (∑ f : Fin m, ((lam f).1 : ℤ) * c f j - g j) =
              g j * g j +
                (∑ e : Fin m, ∑ f : Fin m,
                  c e j * c f j * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) -
                2 * ∑ e : Fin m, g j * c e j * ((lam e).1 : ℤ) := fun j => by
            have hmul_sum : (∑ e : Fin m, ((lam e).1 : ℤ) * c e j) *
                (∑ f : Fin m, ((lam f).1 : ℤ) * c f j) =
                ∑ e : Fin m, ∑ f : Fin m,
                  c e j * c f j * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) := by
              rw [Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
            have hlin_sum : g j * ∑ e : Fin m, ((lam e).1 : ℤ) * c e j =
                ∑ e : Fin m, g j * c e j * ((lam e).1 : ℤ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun e _ => by ring
            linear_combination hmul_sum - 2 * hlin_sum
          simp_rw [hquad_d]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hs1 : (∑ j : Fin d, ∑ e : Fin m, ∑ f : Fin m,
              c e j * c f j * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
              ∑ e : Fin m, ∑ f : Fin m,
                (∑ j : Fin d, c e j * c f j) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => ?_
            simp [Finset.sum_mul]
          have hs2 : (∑ j : Fin d, 2 * ∑ e : Fin m, g j * c e j * ((lam e).1 : ℤ)) =
              2 * ∑ e : Fin m, (∑ j : Fin d, g j * c e j) * ((lam e).1 : ℤ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun e _ => ?_
            simp [Finset.sum_mul]
          rw [hs1, hs2]; ring
        have hmin0 : ∀ idx : (∀ v : Fin k, IncEdge H v → Fin q), coeff_H idx ≠ 0 →
            0 ≤ ∑ v : Fin k, w_wt v (idx v) := by
          intro idx hnz
          have hcons : ∀ e : Fin m, idx (H.src e) ⟨e, .inl rfl⟩ = idx (H.dst e) ⟨e, .inr rfl⟩ := by
            by_contra hnot
            exact hnz (by dsimp [coeff_H]; rw [if_neg hnot])
          rw [hw_sum_eq idx hcons]
          exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
        let T_g : TensorObj K k :=
          { V := fun v => κ v → K
            t := ∑ idx : (∀ v : Fin k, κ v),
              if ∑ v : Fin k, w_wt v (idx v) = 0 then
                coeff_H idx • tprod K (fun v => (Pi.single (idx v) (1 : K) : κ v → K))
              else 0 }
        let T_Y : TensorObj K k :=
          { V := fun v => κ v → K
            t := ∑ idx : (∀ v : Fin k, κ v),
              coeff_H idx • tprod K (fun v => (Pi.single (idx v) (1 : K) : κ v → K)) }
        have hdeg_Tg_Y : Degenerates T_g T_Y := degenerates_of_weights coeff_H w_wt hmin0
        have hY_eq_mult : T_Y.t = (multigraphObj K H q).t := by
          dsimp only [T_Y]
          change (∑ idx : (∀ v : Fin k, κ v),
              coeff_H idx • tprod K (fun v => (Pi.single (idx v) (1 : K) : κ v → K))) =
            ∑ lam : Fin m → Fin q, tprod K (fun v =>
              (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (IncEdge H v → Fin q) → K))
          let embLam : (Fin m → Fin q) → (∀ v : Fin k, κ v) := fun lam v e => lam e.1
          have hemb_inj : Function.Injective embLam := fun l₁ l₂ h => funext fun e =>
            congrFun (congrFun h (H.src e)) ⟨e, .inl rfl⟩
          rw [← Finset.sum_subset (s₁ := Finset.univ.image embLam) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun l₁ _ l₂ _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun lam _ => ?_
            have h1 : coeff_H (embLam lam) = 1 := if_pos fun _ => rfl
            rw [h1, one_smul]
          · intro idx _ hnot
            have hnot_c : ¬ ∀ e : Fin m, idx (H.src e) ⟨e, .inl rfl⟩ = idx (H.dst e) ⟨e, .inr rfl⟩ := by
              intro hcons; apply hnot
              rw [Finset.mem_image]
              refine ⟨fun e => idx (H.src e) ⟨e, .inl rfl⟩, Finset.mem_univ _, funext fun v => funext fun ⟨e, he⟩ => ?_⟩
              rcases he with rfl | rfl
              · rfl
              · change idx (H.src e) ⟨e, .inl rfl⟩ = idx (H.dst e) ⟨e, .inr rfl⟩
                exact hcons e
            dsimp [coeff_H]; rw [if_neg hnot_c, zero_smul]
        have hdeg_Tg : Degenerates T_g (multigraphObj K H q) := by
          have hY_restrict : TensorObj.Restrict T_Y (multigraphObj K H q) :=
            ⟨fun _ => LinearMap.id, by
              change PiTensorProduct.map (fun _ => LinearMap.id) (multigraphObj K H q).t = T_Y.t
              rw [PiTensorProduct.map_id, LinearMap.id_apply, hY_eq_mult]⟩
          exact degenerates_restrict_right hdeg_Tg_Y hY_restrict
        let lamEquiv : Fin R ≃ {lam : Fin m → Fin q // lam ∈ F_g} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let emb_v (v : Fin k) (r : Fin R) : κ v := fun e => (lamEquiv r).1 e.1
        have hemb_inj : ∀ v : Fin k, Function.Injective (emb_v v) := by
          intro v r₁ r₂ heq
          set lam₁ := (lamEquiv r₁).1
          set lam₂ := (lamEquiv r₂).1
          have hinc_eq : ∀ (e : Fin m), H.Incident e v → lam₁ e = lam₂ e := fun e hinc =>
            congrFun heq ⟨e, hinc⟩
          have hΦ₁ : Φ lam₁ = g := (Finset.mem_filter.mp (lamEquiv r₁).2).2
          have hΦ₂ : Φ lam₂ = g := (Finset.mem_filter.mp (lamEquiv r₂).2).2
          let NonInc : Finset (Fin m) := Finset.univ.filter fun e : Fin m => ¬ H.Incident e v
          have hNonInc_le : NonInc.card ≤ d := by
            have hdeg_ge : ℓ ≤ (Finset.univ.filter fun e : Fin m => H.Incident e v).card := by
              rw [← multigraphCutSize_singleton H v]
              exact Finset.inf'_le (multigraphCutSize H) (singleton_mem_properCuts (by omega) v)
            have htot := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin m))) (p := fun e => H.Incident e v)
            rw [Finset.card_univ, Fintype.card_fin] at htot
            dsimp [NonInc, d]; omega
          have hli := hc.2 NonInc hNonInc_le
          have hlin0 : ∑ e : NonInc, (((lam₁ e.1).1 : ℤ) - ((lam₂ e.1).1 : ℤ)) • c e.1 = 0 := by
            funext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            have hdiff := congrFun (hΦ₁.trans hΦ₂.symm) j
            dsimp [Φ] at hdiff
            have hsub_sum : ∑ e : Fin m, (((lam₁ e).1 : ℤ) - ((lam₂ e).1 : ℤ)) * c e j = 0 := by
              simp only [sub_mul, Finset.sum_sub_distrib, hdiff, sub_self]
            rw [Finset.sum_coe_sort NonInc
              (fun e => (((lam₁ e).1 : ℤ) - ((lam₂ e).1 : ℤ)) * c e j)]
            rw [← hsub_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun e : Fin m => ¬ H.Incident e v)]
            have h0 : ∑ e ∈ Finset.univ.filter (fun e : Fin m => ¬ ¬ H.Incident e v),
                (((lam₁ e).1 : ℤ) - ((lam₂ e).1 : ℤ)) * c e j = 0 :=
              Finset.sum_eq_zero fun e he => by
                have hinc : H.Incident e v := not_not.mp (Finset.mem_filter.mp he).2
                rw [hinc_eq e hinc, sub_self, zero_mul]
            dsimp [NonInc]; rw [h0, add_zero]
          have hall0 := (linearIndependent_iff'.mp hli) Finset.univ _ hlin0
          have hlam_eq : lam₁ = lam₂ := funext fun e => by
            by_cases hinc : H.Incident e v
            · exact hinc_eq e hinc
            · have hz := hall0 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hinc⟩⟩
                (Finset.mem_univ _)
              exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp hz))
          exact lamEquiv.injective (Subtype.ext hlam_eq)
        have hR_le_Tg : TensorObj.Restrict (TensorObj.diagObj K k R) T_g := by
          let L_proj : ∀ v : Fin k, T_g.V v →ₗ[K] (TensorObj.diagObj K k R).V v := fun v =>
            { toFun := fun φ r => φ (emb_v v r)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          refine ⟨L_proj, ?_⟩
          change PiTensorProduct.map L_proj (∑ idx : (∀ v : Fin k, κ v),
              if ∑ v : Fin k, w_wt v (idx v) = 0 then
                coeff_H idx • tprod K (s := T_g.V) (fun v => (Pi.single (idx v) (1 : K) : T_g.V v))
              else 0) = (TensorObj.diagObj K k R).t
          erw [lm_sum_b5]
          let diagIdx (r : Fin R) : ∀ v : Fin k, κ v := fun v => emb_v v r
          have hdiagIdx_inj : Function.Injective diagIdx := fun r₁ r₂ h =>
            hemb_inj v_zero (congrFun h v_zero)
          rw [← Finset.sum_subset (s₁ := Finset.univ.image diagIdx) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun r₁ _ r₂ _ h => hdiagIdx_inj h)]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hcons : ∀ e : Fin m, diagIdx r (H.src e) ⟨e, .inl rfl⟩ =
                diagIdx r (H.dst e) ⟨e, .inr rfl⟩ := fun e => rfl
            have hlam_eq : (fun e : Fin m => diagIdx r (H.src e) ⟨e, .inl rfl⟩) = (lamEquiv r).1 := rfl
            have hw0 : ∑ v : Fin k, w_wt v (diagIdx r v) = 0 := by
              rw [hw_sum_eq (diagIdx r) hcons, hlam_eq,
                (Finset.mem_filter.mp (lamEquiv r).2).2, sub_self, dotProduct_zero]
            have hc1 : coeff_H (diagIdx r) = 1 := if_pos hcons
            rw [if_pos hw0, hc1, one_smul]; erw [PiTensorProduct.map_tprod]
            congr 1; funext v; funext s
            change (Pi.single (emb_v v r) (1 : K) : κ v → K) (emb_v v s) =
              (Pi.single r (1 : K) : Fin R → K) s
            by_cases hrs : s = r
            · subst hrs; simp
            · rw [Pi.single_eq_of_ne hrs, Pi.single_eq_of_ne (fun h => hrs (hemb_inj v h))]
          · intro idx _ hnot
            by_cases hw0 : ∑ v : Fin k, w_wt v (idx v) = 0
            · rw [if_pos hw0]
              by_cases hcons : ∀ e : Fin m, idx (H.src e) ⟨e, .inl rfl⟩ = idx (H.dst e) ⟨e, .inr rfl⟩
              · exfalso; apply hnot
                set lam₀ : Fin m → Fin q := fun e => idx (H.src e) ⟨e, .inl rfl⟩
                have hnorm0 := (hw_sum_eq idx hcons).symm.trans hw0
                have hΦ0 : Φ lam₀ = g := by
                  funext j
                  have hsq : ∑ i : Fin d, ((Φ lam₀ - g) i) ^ 2 = 0 := by
                    simpa [dotProduct, sq] using hnorm0
                  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq
                    j (Finset.mem_univ j)
                  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
                let r_star : Fin R := lamEquiv.symm ⟨lam₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ0⟩⟩
                refine Finset.mem_image.mpr ⟨r_star, Finset.mem_univ _, funext fun v => funext fun ⟨e, he⟩ => ?_⟩
                change (lamEquiv r_star).1 e = idx v ⟨e, he⟩
                have hls : (lamEquiv r_star).1 = lam₀ := by simp [r_star]
                rw [hls]
                rcases he with rfl | rfl
                · rfl
                · exact hcons e
              · dsimp [coeff_H]; rw [if_neg hcons, zero_smul, LinearMap.map_zero]
            · rw [if_neg hw0, LinearMap.map_zero]
        have hdeg_R : Degenerates (TensorObj.diagObj K k R) (multigraphObj K H q) :=
          degenerates_restrict_left hR_le_Tg hdeg_Tg
        obtain ⟨a, ha_ord⟩ := hdeg_R
        let h_N (N : ℕ) : ℕ := (a * N + k - 1).choose (k - 1)
        let t_N (N : ℕ) : ℕ := Nat.log q (h_N N) + 1
        have hRN_sub : ∀ N : ℕ, 1 ≤ N →
            R ^ N ≤ Supplement.tensorSubrankObj hk ((multigraphObj K H 2).kronPow (s * (N + t_N N))) := by
          intro N _
          rw [le_tensorSubrankObj_iff hk]
          have hbini := degeneratesOfOrder_le_choose_mul (by omega : 1 ≤ k)
            (degeneratesOfOrder_kronPow ha_ord N)
          have hh_lt : h_N N < q ^ t_N N := Nat.lt_pow_succ_log_self (by omega) (h_N N)
          have h1 : TensorObj.Restrict (TensorObj.diagObj K k (R ^ N))
              ((TensorObj.diagObj K k (h_N N)).kron ((multigraphObj K H q).kronPow N)) :=
            restrict_trans (diagObj_pow_restrict_kronPow R N) hbini
          have h2 : TensorObj.Restrict
              ((TensorObj.diagObj K k (h_N N)).kron ((multigraphObj K H q).kronPow N))
              ((TensorObj.diagObj K k (q ^ t_N N)).kron ((multigraphObj K H q).kronPow N)) :=
            restrict_kron (diag_le_restrict (by omega) hh_lt.le) (restrict_refl _)
          have h3 : TensorObj.Restrict
              ((TensorObj.diagObj K k (q ^ t_N N)).kron ((multigraphObj K H q).kronPow N))
              (((TensorObj.diagObj K k q).kronPow (t_N N)).kron ((multigraphObj K H q).kronPow N)) :=
            restrict_kron (diagObj_pow_restrict_kronPow q (t_N N)) (restrict_refl _)
          have h4 : TensorObj.Restrict
              (((TensorObj.diagObj K k q).kronPow (t_N N)).kron ((multigraphObj K H q).kronPow N))
              (((multigraphObj K H q).kronPow (t_N N)).kron ((multigraphObj K H q).kronPow N)) :=
            restrict_kron (restrict_kronPow (lem_tree_diagonal K hk H hconn (by omega)) (t_N N))
              (restrict_refl _)
          have h5 : TensorObj.Restrict
              (((multigraphObj K H q).kronPow (t_N N)).kron ((multigraphObj K H q).kronPow N))
              ((multigraphObj K H q).kronPow (N + t_N N)) := by
            rw [add_comm N (t_N N)]
            exact kron_kronPow_restrict (multigraphObj K H q) (t_N N) N
          have h6 : TensorObj.Restrict
              ((multigraphObj K H q).kronPow (N + t_N N))
              ((multigraphObj K H 2).kronPow (s * (N + t_N N))) :=
            restrict_trans (restrict_kronPow (multigraphObj_pow_restrict K H s) (N + t_N N))
              (kronPow_mul_restrict (multigraphObj K H 2) s (N + t_N N))
          exact restrict_trans h1 (restrict_trans h2 (restrict_trans h3 (restrict_trans h4 (restrict_trans h5 h6))))
        have htN_div_zero := multigraph_htN_tendsto a k q (by omega) hq2
        have hexp_tend : Filter.Tendsto
            (fun N : ℕ => (N : ℝ) / ((s : ℝ) * ((N : ℝ) + (t_N N : ℝ))))
            Filter.atTop (nhds ((s : ℝ)⁻¹)) := by
          have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
          have hden : Filter.Tendsto (fun N : ℕ => (s : ℝ) * (1 + (t_N N : ℝ) / (N : ℝ)))
              Filter.atTop (nhds ((s : ℝ) * (1 + 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.add htN_div_zero)
          rw [add_zero, mul_one] at hden
          refine (hden.inv₀ hsR_pos.ne').congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
          have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          field_simp [hNR_pos.ne', hsR_pos.ne']
        have hR_rpow_le : (R : ℝ) ^ ((s : ℝ)⁻¹) ≤
            Supplement.tensorAsymptoticSubrank hk (multigraphObj K H 2) := by
          have hR_pos_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
          have htend_R : Filter.Tendsto
              (fun N : ℕ => (R : ℝ) ^ ((N : ℝ) / ((s : ℝ) * ((N : ℝ) + (t_N N : ℝ)))))
              Filter.atTop (nhds ((R : ℝ) ^ ((s : ℝ)⁻¹))) :=
            (Real.continuous_const_rpow hR_pos_R.ne').continuousAt.tendsto.comp hexp_tend
          refine le_of_tendsto htend_R ((Filter.eventually_ge_atTop 1).mono fun N hN1 => ?_)
          have hsub := hRN_sub N hN1
          set M_N := s * (N + t_N N)
          have hMN_pos : 1 ≤ M_N := by dsimp [M_N]; nlinarith
          have hrpow := rpow_tensorSubrankObj_le_asymptoticSubrank hk (multigraphObj K H 2) hMN_pos
          have hcast_le : ((R ^ N : ℕ) : ℝ) ≤
              (Supplement.tensorSubrankObj hk ((multigraphObj K H 2).kronPow M_N) : ℝ) := by
            exact_mod_cast hsub
          refine (le_trans ?_ (Real.rpow_le_rpow (by positivity) hcast_le (by positivity))).trans hrpow
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos_R.le]
          dsimp [M_N]; push_cast; rw [one_div, mul_comm, div_eq_mul_inv]
        have hCR_ge : ((2 : ℝ) ^ ℓ) ^ s ≤ (C_const : ℝ) * (R : ℝ) := by
          have hcast : ((q ^ m : ℕ) : ℝ) ≤ ((C_const * q ^ d * R : ℕ) : ℝ) :=
            by exact_mod_cast hqm_le
          have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := by positivity
          have hqm_split : ((q ^ m : ℕ) : ℝ) = ((q ^ d : ℕ) : ℝ) * (((2 : ℝ) ^ ℓ) ^ s) := by
            have hm_eq : m = d + ℓ := by dsimp [d, ℓ] at hd1 ⊢; omega
            rw [hm_eq, pow_add, Nat.cast_mul]
            dsimp [q]; push_cast
            congr 1; rw [← pow_mul, ← pow_mul, mul_comm]
          rw [hqm_split] at hcast
          push_cast at hcast ⊢
          nlinarith
        refine le_trans ?_ hR_rpow_le
        have h1 : (((2 : ℝ) ^ ℓ) ^ s * (C_const : ℝ)⁻¹) ≤ (R : ℝ) := by
          rw [mul_inv_le_iff₀ (by positivity), mul_comm]; exact hCR_ge
        calc (2 : ℝ) ^ ℓ * ((C_const : ℝ)⁻¹) ^ ((s : ℝ)⁻¹)
            = (((2 : ℝ) ^ ℓ) ^ s * (C_const : ℝ)⁻¹) ^ ((s : ℝ)⁻¹) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.pow_rpow_inv_natCast (by positivity) (by omega)]
          _ ≤ (R : ℝ) ^ ((s : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) h1 (by positivity)
      have hlim_s : Filter.Tendsto
          (fun s : ℕ => (2 : ℝ) ^ ℓ * ((C_const : ℝ)⁻¹) ^ (((s + 1 : ℕ) : ℝ)⁻¹))
          Filter.atTop (nhds ((2 : ℝ) ^ ℓ * ((C_const : ℝ)⁻¹) ^ (0 : ℝ))) :=
        Filter.Tendsto.const_mul _ <|
          ((Real.continuous_const_rpow (inv_ne_zero (by positivity))).tendsto 0).comp <|
            (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      rw [Real.rpow_zero, mul_one] at hlim_s
      have haQ_ge : (2 : ℝ) ^ ℓ ≤ Supplement.tensorAsymptoticSubrank hk (multigraphObj K H 2) :=
        le_of_tendsto' hlim_s fun s => hs_bound (s + 1) (Nat.succ_pos s)
      rw [Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le zero_lt_one haQ_pos), Real.rpow_natCast]
      exact haQ_ge
    · have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      have hsrc0_dst1 : ∀ e : Fin m, H.src e = 0 ∧ H.dst e = 1 := fun e => by
        have hlt := H.src_lt_dst e
        have hs := (H.src e).2; have hd := (H.dst e).2
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have hdiag_le : TensorObj.Restrict (TensorObj.diagObj K 2 (2 ^ m)) (multigraphObj K H 2) := by
        let eAll : (Fin m → Fin 2) ≃ Fin (2 ^ m) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
        let f : ∀ v : Fin 2, (multigraphObj K H 2).V v →ₗ[K] (TensorObj.diagObj K 2 (2 ^ m)).V v := fun v =>
          { toFun := fun φ r => φ (fun e => eAll.symm r e.1)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        refine ⟨f, ?_⟩
        have hmt : (multigraphObj K H 2).t = ∑ lam : Fin m → Fin 2, tprod K (s := (multigraphObj K H 2).V)
            (fun v => (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (multigraphObj K H 2).V v)) := rfl
        erw [hmt, lm_sum_b5]
        refine Fintype.sum_equiv eAll _ _ fun lam => ?_
        erw [PiTensorProduct.map_tprod]
        congr 1; funext v; funext r
        change (Pi.single (fun e : IncEdge H v => lam e.1) (1 : K) : (IncEdge H v → Fin 2) → K)
            (fun e => eAll.symm r e.1) =
          (Pi.single (eAll lam) (1 : K) : Fin (2 ^ m) → K) r
        by_cases hr : r = eAll lam
        · subst hr
          have heq : (fun e : IncEdge H v => eAll.symm (eAll lam) e.1) = fun e => lam e.1 := by
            funext e; simp
          rw [heq, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : (fun e : IncEdge H v => eAll.symm r e.1) ≠ fun e => lam e.1 := by
            intro h; apply hr
            apply eAll.symm.injective
            rw [eAll.symm_apply_apply]
            funext e
            have hv01 : v = 0 ∨ v = 1 := by fin_cases v <;> simp
            rcases hv01 with rfl | rfl
            · exact congrFun h ⟨e, .inl (hsrc0_dst1 e).1.symm⟩
            · exact congrFun h ⟨e, .inr (hsrc0_dst1 e).2.symm⟩
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hr]
      have hsub_ge : (2 ^ m : ℕ) ≤ Supplement.tensorSubrankObj hk ((multigraphObj K H 2).kronPow 1) := by
        rw [le_tensorSubrankObj_iff hk]
        exact restrict_trans hdiag_le (by rw [TensorObj.kronPow]; exact kron_one_restrict _)
      have hℓ_le_m : ℓ ≤ m :=
        (Finset.inf'_le (multigraphCutSize H) (singleton_mem_properCuts hk 0)).trans
          ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin m))
      have haQ_ge : (2 : ℝ) ^ ℓ ≤ Supplement.tensorAsymptoticSubrank hk (multigraphObj K H 2) := by
        have h1 := rpow_tensorSubrankObj_le_asymptoticSubrank hk (multigraphObj K H 2) le_rfl
        norm_num at h1
        calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hℓ_le_m
          _ = ((2 ^ m : ℕ) : ℝ) := by simp
          _ ≤ (Supplement.tensorSubrankObj hk ((multigraphObj K H 2).kronPow 1) : ℝ) := by
              exact_mod_cast hsub_ge
          _ ≤ Supplement.tensorAsymptoticSubrank hk (multigraphObj K H 2) := h1
      rw [Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le zero_lt_one haQ_pos), Real.rpow_natCast]
      exact haQ_ge
  · have hℓ_zero : ℓ = 0 := by
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      let x₀ : Fin k := ⟨0, by omega⟩
      let Comp : Finset (Fin k) := Finset.univ.filter fun y => H.toSimpleGraph.Reachable x₀ y
      have hx₀_mem : x₀ ∈ Comp :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
      have hComp_ne : Comp ≠ Finset.univ := by
        intro huniv; apply hconn
        refine ⟨fun u v => ?_⟩
        have hu : H.toSimpleGraph.Reachable x₀ u :=
          (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ u)).2
        have hv : H.toSimpleGraph.Reachable x₀ v :=
          (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ v)).2
        exact hu.symm.trans hv
      have hComp_cut : Comp ∈ properCuts k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₀, hx₀_mem⟩, hComp_ne⟩
      have hcut0 : multigraphCutSize H Comp = 0 := by
        dsimp [multigraphCutSize]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro e _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hr1 := (Finset.mem_filter.mp h1).2
          have hadj : H.toSimpleGraph.Adj (H.src e) (H.dst e) := ⟨e, .inl ⟨rfl, rfl⟩⟩
          exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.trans hadj.reachable⟩)
        · have hr2 := (Finset.mem_filter.mp h2).2
          have hadj : H.toSimpleGraph.Adj (H.dst e) (H.src e) := ⟨e, .inr ⟨rfl, rfl⟩⟩
          exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2.trans hadj.reachable⟩)
      exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (multigraphCutSize H) hComp_cut).trans_eq hcut0)
    rw [hℓ_zero, Nat.cast_zero]
    exact Real.logb_nonneg one_lt_two haQ_pos

private lemma wt_pow_restrict_kronPow (K : Type u) [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q) (s : ℕ) :
    TensorObj.Restrict (wt K (Matrix.of fun i j => (Q i j) ^ s)) ((wt K Q).kronPow s) := by
  induction s with
  | zero =>
    rw [TensorObj.kronPow]
    let f : ∀ v : Fin n, (TensorObj.oneObj (K := K) (d := n)).V v →ₗ[K]
        (wt K (Matrix.of fun i j => (Q i j) ^ 0)).V v := fun _ =>
      { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine ⟨f, ?_⟩
    change PiTensorProduct.map f (tprod K (s := (TensorObj.oneObj (K := K) (d := n)).V) (fun _ => (1 : K))) =
      ∑ lab ∈ Finset.univ.filter (fun lab : (i j : Fin n) → Fin ((Q i j) ^ 0) => IsSymmLabel lab),
        tprod K (s := (wt K (Matrix.of fun i j => (Q i j) ^ 0)).V)
          (fun v => (Pi.single (lab v) (1 : K) : (wt K (Matrix.of fun i j => (Q i j) ^ 0)).V v))
    erw [PiTensorProduct.map_tprod]
    let z0 : (i j : Fin n) → Fin ((Q i j) ^ 0) := fun _ _ => ⟨0, by simp⟩
    have hz_mem : z0 ∈ Finset.univ.filter
        (fun lab : (i j : Fin n) → Fin ((Q i j) ^ 0) => IsSymmLabel lab) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    rw [← Finset.sum_subset (s₁ := {z0}) (Finset.singleton_subset_iff.mpr hz_mem)]
    · rw [Finset.sum_singleton]
      congr 1; funext v; funext x
      have hx : x = z0 v := funext fun j => Fin.ext (by have := (x j).2; simp at this; omega)
      rw [hx]
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      symm; erw [Pi.single_eq_same]; rfl
    · intro lab _ hne
      exfalso; apply hne
      rw [Finset.mem_singleton]
      funext i j; ext
      have h1 := (lab i j).2; have h2 := (z0 i j).2
      simp at h1 h2; omega
  | succ s ih =>
    rw [TensorObj.kronPow]
    let Qs : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => (Q i j) ^ s
    let Q1s : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => (Q i j) ^ (s + 1)
    have hstep : TensorObj.Restrict (wt K Q1s) ((wt K Q).kron (wt K Qs)) := by
      let eCoord (v j : Fin n) : Fin (Q1s v j) ≃ Fin (Q v j) × Fin (Qs v j) :=
        (finCongr (by simp [Q1s, Qs, pow_succ'])).trans finProdFinEquiv.symm
      let L : ∀ v : Fin n, ((wt K Q).V v ⊗[K] (wt K Qs).V v) →ₗ[K] (wt K Q1s).V v := fun v =>
        TensorProduct.lift
          { toFun := fun g₁ =>
              { toFun := fun g₂ p => g₁ (fun j => (eCoord v j (p j)).1) * g₂ (fun j => (eCoord v j (p j)).2)
                map_add' := fun x y => funext fun p => mul_add _ _ _
                map_smul' := fun r x => funext fun p => by
                  change (g₁ fun j => (eCoord v j (p j)).1) * (r * x fun j => (eCoord v j (p j)).2) =
                    r * ((g₁ fun j => (eCoord v j (p j)).1) * x fun j => (eCoord v j (p j)).2)
                  ring }
            map_add' := fun x y => LinearMap.ext fun g₂ => funext fun p => add_mul _ _ _
            map_smul' := fun r x => LinearMap.ext fun g₂ => funext fun p => by
              change (r * x fun j => (eCoord v j (p j)).1) * (g₂ fun j => (eCoord v j (p j)).2) =
                r * ((x fun j => (eCoord v j (p j)).1) * g₂ fun j => (eCoord v j (p j)).2)
              ring }
      refine ⟨L, ?_⟩
      change PiTensorProduct.map L (interchange (wt K Q).t (wt K Qs).t) = (wt K Q1s).t
      let S₁ := Finset.univ.filter (fun lab : (i j : Fin n) → Fin (Q i j) => IsSymmLabel lab)
      let S₂ := Finset.univ.filter (fun lab : (i j : Fin n) → Fin (Qs i j) => IsSymmLabel lab)
      let S₁₂ := Finset.univ.filter (fun lab : (i j : Fin n) → Fin (Q1s i j) => IsSymmLabel lab)
      have ht1 : (wt K Q).t = ∑ lab ∈ S₁, tprod K (s := (wt K Q).V) (fun v => (Pi.single (lab v) (1 : K) : (wt K Q).V v)) := rfl
      have ht2 : (wt K Qs).t = ∑ lab ∈ S₂, tprod K (s := (wt K Qs).V) (fun v => (Pi.single (lab v) (1 : K) : (wt K Qs).V v)) := rfl
      have ht12 : (wt K Q1s).t = ∑ lab ∈ S₁₂, tprod K (s := (wt K Q1s).V) (fun v => (Pi.single (lab v) (1 : K) : (wt K Q1s).V v)) := rfl
      erw [ht1, ht2, ht12]
      have hinter : interchange (∑ lab₁ ∈ S₁, tprod K (s := (wt K Q).V) (fun v => (Pi.single (lab₁ v) (1 : K) : (wt K Q).V v)))
          (∑ lab₂ ∈ S₂, tprod K (s := (wt K Qs).V) (fun v => (Pi.single (lab₂ v) (1 : K) : (wt K Qs).V v))) =
          ∑ p ∈ S₁ ×ˢ S₂, tprod K (fun v =>
            (Pi.single (p.1 v) (1 : K) : (wt K Q).V v) ⊗ₜ[K]
            (Pi.single (p.2 v) (1 : K) : (wt K Qs).V v)) := by
        conv_lhs => arg 1; erw [lm_sum_b5]
        rw [LinearMap.sum_apply]
        simp_rw [lm_sum_b5]
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => ?_
        exact interchange_tprod_b5 _ _
      erw [hinter, lm_sum_b5]
      let mkL (l₁ : (i j : Fin n) → Fin (Q i j)) (l₂ : (i j : Fin n) → Fin (Qs i j)) :
          (i j : Fin n) → Fin (Q1s i j) := fun i j => (eCoord i j).symm (l₁ i j, l₂ i j)
      have heCoord_symm : ∀ (i j : Fin n) (a : Fin (Q i j)) (b : Fin (Qs i j)),
          ((eCoord i j).symm (a, b) : ℕ) = (finProdFinEquiv (a, b) : ℕ) := fun i j a b => by
        change (finProdFinEquiv (a, b) : ℕ) = (finProdFinEquiv (a, b) : ℕ); rfl
      have heCoord_fst : ∀ (i j : Fin n) (x : Fin (Q1s i j)),
          ((eCoord i j x).1 : ℕ) = x.1 / Qs i j := fun i j x => by
        dsimp [eCoord]; rfl
      have heCoord_snd : ∀ (i j : Fin n) (x : Fin (Q1s i j)),
          ((eCoord i j x).2 : ℕ) = x.1 % Qs i j := fun i j x => by
        dsimp [eCoord]; rfl
      refine Finset.sum_bij (fun p _ => mkL p.1 p.2) ?_ ?_ ?_ ?_
      · rintro ⟨l₁, l₂⟩ hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hs1 := (Finset.mem_filter.mp hp1).2
        have hs2 := (Finset.mem_filter.mp hp2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩
        dsimp [mkL]
        rw [heCoord_symm, heCoord_symm]
        have h1 : (l₁ i j : ℕ) = l₁ j i := hs1 i j
        have h2 : (l₂ i j : ℕ) = l₂ j i := hs2 i j
        have hQs_ji : Qs j i = Qs i j := by dsimp [Qs]; rw [(hQ.1.apply j i).symm]
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat, Fin.val_mk]
        rw [h1, h2]; congr 2; exact hQs_ji.symm
      · rintro ⟨l₁, l₂⟩ _ ⟨l₁', l₂'⟩ _ heq
        refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
        · have h := congrArg (fun x => (eCoord i j x).1) (congrFun (congrFun heq i) j)
          simpa [mkL] using h
        · have h := congrArg (fun x => (eCoord i j x).2) (congrFun (congrFun heq i) j)
          simpa [mkL] using h
      · intro lab hlab
        have hs := (Finset.mem_filter.mp hlab).2
        refine ⟨(fun i j => (eCoord i j (lab i j)).1, fun i j => (eCoord i j (lab i j)).2),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩⟩, ?_⟩
        · rw [heCoord_fst, heCoord_fst, hs i j]; dsimp [Qs]; rw [(hQ.1.apply j i).symm]
        · rw [heCoord_snd, heCoord_snd, hs i j]; dsimp [Qs]; rw [(hQ.1.apply j i).symm]
        · funext i j; dsimp [mkL]; simp
      · rintro ⟨l₁, l₂⟩ _
        erw [PiTensorProduct.map_tprod]
        congr 1; funext v; funext p
        change (Pi.single (l₁ v) (1 : K) : (wt K Q).V v) (fun j => (eCoord v j (p j)).1) *
            (Pi.single (l₂ v) (1 : K) : (wt K Qs).V v) (fun j => (eCoord v j (p j)).2) =
          (Pi.single (mkL l₁ l₂ v) (1 : K) : (wt K Q1s).V v) p
        by_cases hp : p = mkL l₁ l₂ v
        · subst hp
          have h1 : (fun j => (eCoord v j (mkL l₁ l₂ v j)).1) = l₁ v := funext fun j => by
            dsimp [mkL]; simp
          have h2 : (fun j => (eCoord v j (mkL l₁ l₂ v j)).2) = l₂ v := funext fun j => by
            dsimp [mkL]; simp
          rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, mul_one]
        · rw [Pi.single_eq_of_ne hp]
          have hne : (fun j => (eCoord v j (p j)).1, fun j => (eCoord v j (p j)).2) ≠ (l₁ v, l₂ v) := by
            intro h; apply hp; funext j
            apply (eCoord v j).injective
            rw [show (eCoord v j) (mkL l₁ l₂ v j) = (l₁ v j, l₂ v j) from (eCoord v j).apply_symm_apply _]
            exact Prod.ext (congrFun (congrArg Prod.fst h) j) (congrFun (congrArg Prod.snd h) j)
          rcases ne_or_eq (fun j => (eCoord v j (p j)).1) (l₁ v) with h1 | h1
          · rw [Pi.single_eq_of_ne h1, zero_mul]
          · have h2 : (fun j => (eCoord v j (p j)).2) ≠ l₂ v := fun h2 => hne (Prod.ext h1 h2)
            rw [Pi.single_eq_of_ne h2, mul_zero]
    exact restrict_trans hstep (restrict_kron (restrict_refl _) ih)

private lemma wt_mono_restrict (K : Type u) [Field K] {n : ℕ}
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℕ} (hle : ∀ i j, Q₁ i j ≤ Q₂ i j) :
    TensorObj.Restrict (wt K Q₁) (wt K Q₂) := by
  let f : ∀ v : Fin n, (wt K Q₂).V v →ₗ[K] (wt K Q₁).V v := fun v =>
    { toFun := fun φ x => φ (fun j => Fin.castLE (hle v j) (x j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  let S₁ := Finset.univ.filter (fun lab : (i j : Fin n) → Fin (Q₁ i j) => IsSymmLabel lab)
  let S₂ := Finset.univ.filter (fun lab : (i j : Fin n) → Fin (Q₂ i j) => IsSymmLabel lab)
  let emb (lab : (i j : Fin n) → Fin (Q₁ i j)) : (i j : Fin n) → Fin (Q₂ i j) :=
    fun i j => Fin.castLE (hle i j) (lab i j)
  have hemb_inj : Function.Injective emb := fun l₁ l₂ h => funext fun i => funext fun j =>
    Fin.castLE_injective (hle i j) (congrFun (congrFun h i) j)
  have ht1 : (wt K Q₁).t = ∑ lab ∈ S₁, tprod K (s := (wt K Q₁).V)
      (fun v => (Pi.single (lab v) (1 : K) : (wt K Q₁).V v)) := rfl
  have ht2 : (wt K Q₂).t = ∑ lab ∈ S₂, tprod K (s := (wt K Q₂).V)
      (fun v => (Pi.single (lab v) (1 : K) : (wt K Q₂).V v)) := rfl
  change PiTensorProduct.map f (wt K Q₂).t = (wt K Q₁).t
  erw [ht1, ht2, lm_sum_b5]
  rw [← Finset.sum_subset (s₁ := S₁.image emb) (fun x hx => by
    obtain ⟨lab, hlab, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩
    exact (Finset.mem_filter.mp hlab).2 i j)]
  · rw [Finset.sum_image (fun l₁ _ l₂ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun lab _ => ?_
    erw [PiTensorProduct.map_tprod]
    congr 1; funext v; funext x
    change (Pi.single (emb lab v) (1 : K) : (wt K Q₂).V v) (fun j => Fin.castLE (hle v j) (x j)) =
      (Pi.single (lab v) (1 : K) : (wt K Q₁).V v) x
    by_cases hx : x = lab v
    · subst hx; simp [emb]
    · have hne : (fun j => Fin.castLE (hle v j) (x j)) ≠ emb lab v := fun h => hx <|
        funext fun j => Fin.castLE_injective (hle v j) (congrFun h j)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hx]
  · intro lab₂ hlab₂ hnot
    have hs₂ := (Finset.mem_filter.mp hlab₂).2
    have hex : ∃ i j : Fin n, Q₁ i j ≤ (lab₂ i j).1 := by
      by_contra hall; push Not at hall
      apply hnot; rw [Finset.mem_image]
      refine ⟨fun i j => ⟨(lab₂ i j).1, hall i j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => hs₂ i j⟩,
        funext fun i => funext fun j => Fin.ext rfl⟩
    obtain ⟨i, j, hij⟩ := hex
    erw [PiTensorProduct.map_tprod]
    refine (PiTensorProduct.tprod K).map_coord_zero i ?_
    funext x
    change (Pi.single (lab₂ i) (1 : K) : (wt K Q₂).V i) (fun j' => Fin.castLE (hle i j') (x j')) = 0
    rw [Pi.single_eq_of_ne]
    intro h
    have hxj := congrArg Fin.val (congrFun h j)
    have hlt := (x j).2
    dsimp at hxj; omega

private lemma apply_sigma_equiv_b5 {α : Type*} {P : α → Type*} {N : ℕ}
    (eEquiv : Fin N ≃ Σ a : α, P a) (f : ∀ a : α, P a → Fin 2) (a : α) (r : P a) :
    f (eEquiv (eEquiv.symm ⟨a, r⟩)).1 (eEquiv (eEquiv.symm ⟨a, r⟩)).2 = f a r := by
  rw [eEquiv.apply_symm_apply]

private lemma multigraph_le_wt_Qs (K : Type u) [Field K] {n : ℕ}
    (Q_s : Matrix (Fin n) (Fin n) ℕ) (hQs_dim : IsDimMatrix Q_s)
    (upperPairs : Finset (Fin n × Fin n))
    (mult : Fin n × Fin n → ℕ)
    (hmul_eq : ∀ p ∈ upperPairs, Q_s p.1 p.2 = 2 ^ mult p)
    (hmul_other : ∀ {i j : Fin n}, i < j → (i, j) ∉ upperPairs → Q_s i j = 1)
    (eEquiv : Fin (Fintype.card (Σ p : {p : Fin n × Fin n // p ∈ upperPairs}, Fin (mult p.1))) ≃
      Σ p : {p : Fin n × Fin n // p ∈ upperPairs}, Fin (mult p.1))
    (H_s : LooplessMultigraph n _)
    (hsrc_eq : ∀ e, H_s.src e = (eEquiv e).1.1.1)
    (hdst_eq : ∀ e, H_s.dst e = (eEquiv e).1.1.2) :
    TensorObj.Restrict (multigraphObj K H_s 2) (wt K Q_s) := by
  let E_s := Σ p : {p : Fin n × Fin n // p ∈ upperPairs}, Fin (mult p.1)
  let edgeFinEquiv (p : {p : Fin n × Fin n // p ∈ upperPairs}) :
      (Fin (mult p.1) → Fin 2) ≃ Fin (Q_s p.1.1 p.1.2) :=
    Fintype.equivFinOfCardEq (by simp [hmul_eq p.1 p.2, Fintype.card_pi, Fintype.card_fin])
  let toLab (lam : Fin (Fintype.card E_s) → Fin 2) (i j : Fin n) : Fin (Q_s i j) :=
    if hij : i < j then
      if hmem : (i, j) ∈ upperPairs then
        let p : {p : Fin n × Fin n // p ∈ upperPairs} := ⟨(i, j), hmem⟩
        edgeFinEquiv p fun r => lam (eEquiv.symm ⟨p, r⟩)
      else ⟨0, hQs_dim.2.1 i j⟩
    else if hji : j < i then
      if hmem : (j, i) ∈ upperPairs then
        let p : {p : Fin n × Fin n // p ∈ upperPairs} := ⟨(j, i), hmem⟩
        Fin.cast (hQs_dim.1.apply i j) (edgeFinEquiv p fun r => lam (eEquiv.symm ⟨p, r⟩))
      else ⟨0, hQs_dim.2.1 i j⟩
    else ⟨0, hQs_dim.2.1 i j⟩
  have hmem_pair : ∀ e, ((H_s.src e, H_s.dst e)) ∈ upperPairs := fun e => by
    rw [hsrc_eq e, hdst_eq e]; exact (eEquiv e).1.2
  let L : ∀ v : Fin n, (wt K Q_s).V v →ₗ[K] (multigraphObj K H_s 2).V v := fun v =>
    { toFun := fun g f => by
        let φ : (j : Fin n) → Fin (Q_s v j) := fun j =>
          if hvj : v < j then
            if hmem : (v, j) ∈ upperPairs then
              let p : {p : Fin n × Fin n // p ∈ upperPairs} := ⟨(v, j), hmem⟩
              edgeFinEquiv p fun r => f ⟨eEquiv.symm ⟨p, r⟩, .inl (by
                rw [hsrc_eq, eEquiv.apply_symm_apply])⟩
            else ⟨0, hQs_dim.2.1 v j⟩
          else if hjv : j < v then
            if hmem : (j, v) ∈ upperPairs then
              let p : {p : Fin n × Fin n // p ∈ upperPairs} := ⟨(j, v), hmem⟩
              Fin.cast (hQs_dim.1.apply v j)
                (edgeFinEquiv p fun r => f ⟨eEquiv.symm ⟨p, r⟩, .inr (by
                  rw [hdst_eq, eEquiv.apply_symm_apply])⟩)
            else ⟨0, hQs_dim.2.1 v j⟩
          else ⟨0, hQs_dim.2.1 v j⟩
        exact g φ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL_toLab : ∀ (v : Fin n) (lam : Fin (Fintype.card E_s) → Fin 2),
      L v (Pi.single (toLab lam v) (1 : K)) =
        (Pi.single (fun e : IncEdge H_s v => lam e.1) (1 : K) : (multigraphObj K H_s 2).V v) := by
    intro v lam
    funext f
    change (Pi.single (toLab lam v) (1 : K) : ((j : Fin n) → Fin (Q_s v j)) → K) _ =
      (Pi.single (fun e : IncEdge H_s v => lam e.1) (1 : K) : (IncEdge H_s v → Fin 2) → K) f
    rw [Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun h => funext fun ⟨e, he⟩ => ?_, fun h => funext fun j => ?_⟩ rfl rfl
    · have hmem := hmem_pair e
      rcases he with hv | hv
      · have hlt : v < H_s.dst e := hv ▸ H_s.src_lt_dst e
        have hmem' : (v, H_s.dst e) ∈ upperPairs := hv ▸ hmem
        have h1 := congrFun h (H_s.dst e)
        dsimp only at h1
        rw [dif_pos hlt, dif_pos hmem'] at h1
        dsimp only [toLab] at h1
        rw [dif_pos hlt, dif_pos hmem'] at h1
        let p_e : {p : Fin n × Fin n // p ∈ upperPairs} := ⟨(v, H_s.dst e), hmem'⟩
        have hp_eq : (eEquiv e).1 = p_e :=
          Subtype.ext (Prod.ext ((hsrc_eq e).symm.trans hv.symm) (hdst_eq e).symm)
        let r_e : Fin (mult p_e.1) := Fin.cast (congrArg (fun x => mult x.1) hp_eq) (eEquiv e).2
        have hinj := congrFun ((edgeFinEquiv p_e).injective h1) r_e
        have heeq : eEquiv.symm ⟨p_e, r_e⟩ = e := eEquiv.symm_apply_eq.mpr <|
          Sigma.ext hp_eq.symm ((Fin.heq_ext_iff (congrArg (fun x => mult x.1) hp_eq)).mpr (by simp [r_e])).symm
        dsimp only [p_e] at heeq
        simpa [heeq] using hinj
      · have hlt : H_s.src e < v := hv ▸ H_s.src_lt_dst e
        have hnot : ¬ v < H_s.src e := not_lt.mpr hlt.le
        have hmem' : (H_s.src e, v) ∈ upperPairs := hv ▸ hmem
        have h1 := congrFun h (H_s.src e)
        dsimp only at h1
        rw [dif_neg hnot, dif_pos hlt, dif_pos hmem'] at h1
        dsimp only [toLab] at h1
        rw [dif_neg hnot, dif_pos hlt, dif_pos hmem'] at h1
        have h1' := Fin.cast_injective _ h1
        let p_e : {p : Fin n × Fin n // p ∈ upperPairs} := ⟨(H_s.src e, v), hmem'⟩
        have hp_eq : (eEquiv e).1 = p_e :=
          Subtype.ext (Prod.ext (hsrc_eq e).symm ((hdst_eq e).symm.trans hv.symm))
        let r_e : Fin (mult p_e.1) := Fin.cast (congrArg (fun x => mult x.1) hp_eq) (eEquiv e).2
        have hinj := congrFun ((edgeFinEquiv p_e).injective h1') r_e
        have heeq : eEquiv.symm ⟨p_e, r_e⟩ = e := eEquiv.symm_apply_eq.mpr <|
          Sigma.ext hp_eq.symm ((Fin.heq_ext_iff (congrArg (fun x => mult x.1) hp_eq)).mpr (by simp [r_e])).symm
        dsimp only [p_e] at heeq
        simpa [heeq] using hinj
    · by_cases hvj : v < j
      · by_cases hmem : (v, j) ∈ upperPairs
        · rw [dif_pos hvj, dif_pos hmem]; dsimp only [toLab]; rw [dif_pos hvj, dif_pos hmem]
          congr 1; funext r; exact congrFun h ⟨_, .inl (by rw [hsrc_eq, eEquiv.apply_symm_apply])⟩
        · rw [dif_pos hvj, dif_neg hmem]; dsimp only [toLab]; rw [dif_pos hvj, dif_neg hmem]
      · by_cases hjv : j < v
        · by_cases hmem : (j, v) ∈ upperPairs
          · rw [dif_neg hvj, dif_pos hjv, dif_pos hmem]; dsimp only [toLab]
            rw [dif_neg hvj, dif_pos hjv, dif_pos hmem]
            congr 2; funext r; exact congrFun h ⟨_, .inr (by rw [hdst_eq, eEquiv.apply_symm_apply])⟩
          · rw [dif_neg hvj, dif_pos hjv, dif_neg hmem]; dsimp only [toLab]
            rw [dif_neg hvj, dif_pos hjv, dif_neg hmem]
        · rw [dif_neg hvj, dif_neg hjv]; dsimp only [toLab]; rw [dif_neg hvj, dif_neg hjv]
  refine ⟨L, ?_⟩
  let S_q := Finset.univ.filter (fun lab : (i j : Fin n) → Fin (Q_s i j) => IsSymmLabel lab)
  have hwt_t : (wt K Q_s).t = ∑ lab ∈ S_q, tprod K (s := (wt K Q_s).V)
      (fun v => (Pi.single (lab v) (1 : K) : (wt K Q_s).V v)) := rfl
  have hmt_t : (multigraphObj K H_s 2).t = ∑ lam : Fin (Fintype.card E_s) → Fin 2,
      tprod K (s := (multigraphObj K H_s 2).V)
        (fun v => (Pi.single (fun e : IncEdge H_s v => lam e.1) (1 : K) : (multigraphObj K H_s 2).V v)) := rfl
  change PiTensorProduct.map L (wt K Q_s).t = (multigraphObj K H_s 2).t
  erw [hwt_t, hmt_t, lm_sum_b5]
  have htoLab_symm : ∀ lam, toLab lam ∈ S_q := fun lam =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => by
      rcases lt_trichotomy i j with hij | rfl | hji
      · by_cases hmem : (i, j) ∈ upperPairs
        · dsimp only [toLab]; rw [dif_pos hij, dif_pos hmem, dif_neg (not_lt.mpr hij.le), dif_pos hij, dif_pos hmem]; simp
        · dsimp only [toLab]; rw [dif_pos hij, dif_neg hmem, dif_neg (not_lt.mpr hij.le), dif_pos hij, dif_neg hmem]
      · rfl
      · by_cases hmem : (j, i) ∈ upperPairs
        · dsimp only [toLab]; rw [dif_neg (not_lt.mpr hji.le), dif_pos hji, dif_pos hmem, dif_pos hji, dif_pos hmem]; simp
        · dsimp only [toLab]; rw [dif_neg (not_lt.mpr hji.le), dif_pos hji, dif_neg hmem, dif_pos hji, dif_neg hmem]⟩
  have htoLab_inj : Function.Injective toLab := fun l₁ l₂ heq => funext fun e => by
    have hlt := H_s.src_lt_dst e
    have hmem := hmem_pair e
    have h1 := congrFun (congrFun heq (H_s.src e)) (H_s.dst e)
    dsimp only [toLab] at h1; rw [dif_pos hlt, dif_pos hmem, dif_pos hlt, dif_pos hmem] at h1
    let p_e : {p : Fin n × Fin n // p ∈ upperPairs} := ⟨(H_s.src e, H_s.dst e), hmem⟩
    have hp_eq : (eEquiv e).1 = p_e :=
      Subtype.ext (Prod.ext (hsrc_eq e).symm (hdst_eq e).symm)
    let r_e : Fin (mult p_e.1) := Fin.cast (congrArg (fun x => mult x.1) hp_eq) (eEquiv e).2
    have hinj := congrFun ((edgeFinEquiv p_e).injective h1) r_e
    have heeq : eEquiv.symm ⟨p_e, r_e⟩ = e := eEquiv.symm_apply_eq.mpr <|
      Sigma.ext hp_eq.symm ((Fin.heq_ext_iff (congrArg (fun x => mult x.1) hp_eq)).mpr (by simp [r_e])).symm
    dsimp only [p_e] at heeq
    simpa [heeq] using hinj
  have htoLab_surj : ∀ lab ∈ S_q, ∃ lam ∈ (Finset.univ : Finset (Fin (Fintype.card E_s) → Fin 2)),
      toLab lam = lab := fun lab hlab => by
    have hsym := (Finset.mem_filter.mp hlab).2
    let f_lam (p : {p : Fin n × Fin n // p ∈ upperPairs}) (r : Fin (mult p.1)) : Fin 2 :=
      (edgeFinEquiv p).symm (lab p.1.1 p.1.2) r
    let lam : Fin (Fintype.card E_s) → Fin 2 := fun e => f_lam (eEquiv e).1 (eEquiv e).2
    refine ⟨lam, Finset.mem_univ _, funext fun i => funext fun j => Fin.ext ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hmem : (i, j) ∈ upperPairs
      · dsimp only [toLab, lam]; rw [dif_pos hij, dif_pos hmem]
        have heq_f : (fun r => f_lam (eEquiv (eEquiv.symm ⟨⟨(i, j), hmem⟩, r⟩)).1
            (eEquiv (eEquiv.symm ⟨⟨(i, j), hmem⟩, r⟩)).2) =
            (edgeFinEquiv ⟨(i, j), hmem⟩).symm (lab i j) := by
          funext r; exact apply_sigma_equiv_b5 eEquiv f_lam ⟨(i, j), hmem⟩ r
        rw [heq_f, Equiv.apply_symm_apply]
      · dsimp only [toLab]; rw [dif_pos hij, dif_neg hmem]
        have h1 := hmul_other hij hmem
        have h2 := (lab i j).2; dsimp; omega
    · dsimp only [toLab]; rw [dif_neg (lt_irrefl i), dif_neg (lt_irrefl i)]
      have h1 := hQs_dim.2.2 i; have h2 := (lab i i).2; dsimp; omega
    · by_cases hmem : (j, i) ∈ upperPairs
      · dsimp only [toLab, lam]; rw [dif_neg (not_lt.mpr hji.le), dif_pos hji, dif_pos hmem]
        have heq_f : (fun r => f_lam (eEquiv (eEquiv.symm ⟨⟨(j, i), hmem⟩, r⟩)).1
            (eEquiv (eEquiv.symm ⟨⟨(j, i), hmem⟩, r⟩)).2) =
            (edgeFinEquiv ⟨(j, i), hmem⟩).symm (lab j i) := by
          funext r; exact apply_sigma_equiv_b5 eEquiv f_lam ⟨(j, i), hmem⟩ r
        rw [heq_f, Equiv.apply_symm_apply]; exact (hsym i j).symm
      · dsimp only [toLab]; rw [dif_neg (not_lt.mpr hji.le), dif_pos hji, dif_neg hmem]
        have h1 : Q_s i j = 1 := (hQs_dim.1.apply i j).symm.trans (hmul_other hji hmem)
        have h2 := (lab i j).2; dsimp; omega
  symm
  refine Finset.sum_bij (fun lam _ => toLab lam) (fun lam _ => htoLab_symm lam)
    (fun l₁ _ l₂ _ h => htoLab_inj h) (fun b hb => let ⟨a, ha, h⟩ := htoLab_surj b hb; ⟨a, ha, h⟩) fun lam _ => ?_
  erw [PiTensorProduct.map_tprod]
  congr 1; funext v
  exact (hL_toLab v lam).symm

private def upperPairsB5 (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

private noncomputable def multB5 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (p : Fin n × Fin n) : ℕ :=
  ⌊(s : ℝ) * logWeight Q p.1 p.2⌋₊

private noncomputable def QsMatB5 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i = j then 1 else 2 ^ ⌊(s : ℝ) * logWeight Q i j⌋₊

private noncomputable abbrev EsB5 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) : Type :=
  Σ p : {p : Fin n × Fin n // p ∈ upperPairsB5 n}, Fin (multB5 Q s p.1)

private noncomputable def HsB5 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) :
    LooplessMultigraph n (Fintype.card (EsB5 Q s)) :=
  let eEquiv : Fin (Fintype.card (EsB5 Q s)) ≃ EsB5 Q s := (Fintype.equivFin (EsB5 Q s)).symm
  { src := fun e => (eEquiv e).1.1.1
    dst := fun e => (eEquiv e).1.1.2
    src_lt_dst := fun e => (Finset.mem_filter.mp (eEquiv e).1.2).2 }

private lemma thm_B_5_log_ge {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q) {s : ℕ} (hs1 : 1 ≤ s) :
    (multigraphMinCut hn (HsB5 Q s) : ℝ) ≤
      (s : ℝ) * Real.logb 2 (Supplement.tensorAsymptoticSubrank hn (wt K Q)) := by
  set W := logWeight Q
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  let eEquiv : Fin (Fintype.card (EsB5 Q s)) ≃ EsB5 Q s := (Fintype.equivFin (EsB5 Q s)).symm
  let H_s := HsB5 Q s
  let Q_s := QsMatB5 Q s
  have hQs_dim : IsDimMatrix Q_s :=
    ⟨by ext i j; simp only [Q_s, QsMatB5, Matrix.transpose_apply, Matrix.of_apply]
        by_cases hij : j = i
        · subst hij; simp
        · rw [if_neg hij, if_neg (Ne.symm hij)]
          have hWs : W j i = W i j := congrArg (Real.logb 2 ∘ Nat.cast) (hQ.1.apply i j)
          dsimp [W] at hWs; rw [hWs],
     fun i j => by
       simp only [Q_s, QsMatB5, Matrix.of_apply]; split_ifs
       · exact le_rfl
       · exact Nat.one_le_pow _ 2 (by decide),
     fun i => by simp [Q_s, QsMatB5]⟩
  have hHs_le_Qs : TensorObj.Restrict (multigraphObj K H_s 2) (wt K Q_s) :=
    multigraph_le_wt_Qs K Q_s hQs_dim (upperPairsB5 n)
      (multB5 Q s) (fun p hp => by simp [Q_s, QsMatB5, (Finset.mem_filter.mp hp).2.ne, multB5])
      (fun {i j} hij hnot => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) hnot)
      eEquiv H_s (fun _ => rfl) (fun _ => rfl)
  have hQs_le_pow : TensorObj.Restrict (wt K Q_s) ((wt K Q).kronPow s) := by
    have hle_mat : ∀ i j, Q_s i j ≤ (Q i j) ^ s := fun i j => by
      dsimp [Q_s, QsMatB5]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, hQ.2.2 i, one_pow]
      · rw [if_neg hij]
        have hfl_le : (⌊(s : ℝ) * W i j⌋₊ : ℝ) ≤ (s : ℝ) * W i j :=
          Nat.floor_le (mul_nonneg hsR_pos.le (Real.logb_nonneg one_lt_two (by exact_mod_cast hQ.2.1 i j)))
        have hQij_pos : (0 : ℝ) < (Q i j : ℝ) := by exact_mod_cast hQ.2.1 i j
        have hR_le : ((2 ^ ⌊(s : ℝ) * W i j⌋₊ : ℕ) : ℝ) ≤ (((Q i j) ^ s : ℕ) : ℝ) := by
          calc ((2 ^ ⌊(s : ℝ) * W i j⌋₊ : ℕ) : ℝ)
              = (2 : ℝ) ^ (⌊(s : ℝ) * W i j⌋₊ : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
            _ ≤ (2 : ℝ) ^ ((s : ℝ) * W i j) := Real.rpow_le_rpow_of_exponent_le one_le_two hfl_le
            _ = ((2 : ℝ) ^ W i j) ^ (s : ℝ) := by rw [mul_comm, Real.rpow_mul zero_le_two]
            _ = (Q i j : ℝ) ^ (s : ℝ) := by
                dsimp [W, logWeight]
                rw [Real.rpow_logb zero_lt_two (by norm_num) hQij_pos]
            _ = (((Q i j) ^ s : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
        exact_mod_cast hR_le
    exact restrict_trans (wt_mono_restrict K hle_mat) (wt_pow_restrict_kronPow K Q hQ s)
  have hHs_le_pow : TensorObj.Restrict (multigraphObj K H_s 2) ((wt K Q).kronPow s) :=
    restrict_trans hHs_le_Qs hQs_le_pow
  have hasub_le_pow : Supplement.tensorAsymptoticSubrank hn (multigraphObj K H_s 2) ≤
      (Supplement.tensorAsymptoticSubrank hn (wt K Q)) ^ s := by
    refine ciSup_le fun N => ?_
    have hsub_le : Supplement.tensorSubrankObj hn ((multigraphObj K H_s 2).kronPow (N + 1)) ≤
        Supplement.tensorSubrankObj hn ((wt K Q).kronPow (s * (N + 1))) :=
      tensorSubrankObj_mono hn
        (restrict_trans (restrict_kronPow hHs_le_pow (N + 1)) (kronPow_mul_restrict (wt K Q) s (N + 1)))
    have hMN_pos : 1 ≤ s * (N + 1) := by nlinarith
    have hrpow := rpow_tensorSubrankObj_le_asymptoticSubrank hn (wt K Q) hMN_pos
    have hrpow' : (Supplement.tensorSubrankObj hn ((wt K Q).kronPow (s * (N + 1))) : ℝ) ^
          ((1 : ℝ) / ((s : ℝ) * ((N : ℝ) + 1))) ≤
        Supplement.tensorAsymptoticSubrank hn (wt K Q) := by
      convert hrpow using 2; push_cast; rfl
    have hcast_le : (Supplement.tensorSubrankObj hn ((multigraphObj K H_s 2).kronPow (N + 1)) : ℝ) ^
          ((1 : ℝ) / (N + 1)) ≤
        ((Supplement.tensorSubrankObj hn ((wt K Q).kronPow (s * (N + 1))) : ℝ) ^
          ((1 : ℝ) / ((s : ℝ) * ((N : ℝ) + 1)))) ^ s := by
      rw [← Real.rpow_natCast ((_ : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      rw [show ((1 : ℝ) / ((s : ℝ) * ((N : ℝ) + 1))) * (s : ℝ) = (1 : ℝ) / ((N : ℝ) + 1) by
        field_simp [hsR_pos.ne']]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsub_le) (by positivity)
    exact hcast_le.trans (pow_le_pow_left₀ (by positivity) hrpow' s)
  have h1 := multigraphObj_le_log (K := K) hn H_s
  have h1sub : 1 ≤ Supplement.tensorSubrankObj hn ((multigraphObj K H_s 2).kronPow 1) :=
    one_le_tensorSubrankObj_multigraph K hn H_s
  have h1rpow := rpow_tensorSubrankObj_le_asymptoticSubrank hn (multigraphObj K H_s 2) le_rfl
  norm_num at h1rpow
  have h1cast : (1 : ℝ) ≤ (Supplement.tensorSubrankObj hn ((multigraphObj K H_s 2).kronPow 1) : ℝ) := by
    exact_mod_cast h1sub
  have haQ_Hs_pos : 0 < Supplement.tensorAsymptoticSubrank hn (multigraphObj K H_s 2) :=
    lt_of_lt_of_le zero_lt_one (h1cast.trans h1rpow)
  have hlog := Real.log_le_log haQ_Hs_pos hasub_le_pow
  rw [Real.log_pow] at hlog
  have hlogb : Real.logb 2 (Supplement.tensorAsymptoticSubrank hn (multigraphObj K H_s 2)) ≤
      (s : ℝ) * Real.logb 2 (Supplement.tensorAsymptoticSubrank hn (wt K Q)) := by
    dsimp [Real.logb]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  exact h1.trans hlogb

private lemma minCut_le_cutWeight_b5 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (hS : S.Nonempty ∧ S ≠ Finset.univ) :
    Supplement.minCut W ≤ cutWeight W S :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range
    (fun T : {T : Finset (Fin n) // T.Nonempty ∧ T ≠ Finset.univ} => cutWeight W T.1))) ⟨S, hS⟩

private lemma thm_B_5_approx {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q) {s : ℕ} (hs1 : 1 ≤ s) :
    (s : ℝ) * Supplement.minCut (logWeight Q) - (((upperPairsB5 n).card : ℕ) : ℝ) ≤
      (s : ℝ) * Real.logb 2 (Supplement.tensorAsymptoticSubrank hn (wt K Q)) := by
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hlog_ge := thm_B_5_log_ge (K := K) hn Q hQ hs1
  let eEquiv : Fin (Fintype.card (EsB5 Q s)) ≃ EsB5 Q s := (Fintype.equivFin (EsB5 Q s)).symm
  let H_s := HsB5 Q s
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ :=
    Finset.exists_mem_eq_inf' (properCuts_nonempty hn) (multigraphCutSize H_s)
  have hcut_S0 : multigraphCutSize H_s S₀ =
      ∑ p ∈ (upperPairsB5 n).filter (fun p => (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀)),
        multB5 Q s p := by
    dsimp [multigraphCutSize]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← eEquiv.symm.sum_comp]
    have hsimp : ∀ x : EsB5 Q s,
        (if (H_s.src (eEquiv.symm x) ∈ S₀ ∧ H_s.dst (eEquiv.symm x) ∉ S₀) ∨
            (H_s.src (eEquiv.symm x) ∉ S₀ ∧ H_s.dst (eEquiv.symm x) ∈ S₀) then 1 else 0) =
        if (x.1.1.1 ∈ S₀ ∧ x.1.1.2 ∉ S₀) ∨ (x.1.1.1 ∉ S₀ ∧ x.1.1.2 ∈ S₀) then 1 else 0 := fun x => by
      have hs : H_s.src (eEquiv.symm x) = x.1.1.1 := by
        dsimp only [H_s, HsB5, eEquiv]; rw [Equiv.apply_symm_apply]
      have hd : H_s.dst (eEquiv.symm x) = x.1.1.2 := by
        dsimp only [H_s, HsB5, eEquiv]; rw [Equiv.apply_symm_apply]
      rw [hs, hd]
    simp_rw [hsimp]
    rw [Fintype.sum_sigma]
    have hinner : ∀ x : {p : Fin n × Fin n // p ∈ upperPairsB5 n},
        (∑ _ : Fin (multB5 Q s x.1),
          if (x.1.1 ∈ S₀ ∧ x.1.2 ∉ S₀) ∨ (x.1.1 ∉ S₀ ∧ x.1.2 ∈ S₀) then 1 else 0) =
        if (x.1.1 ∈ S₀ ∧ x.1.2 ∉ S₀) ∨ (x.1.1 ∉ S₀ ∧ x.1.2 ∈ S₀) then multB5 Q s x.1 else 0 :=
      fun x => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_coe_sort (upperPairsB5 n)
      (fun p => if (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀) then multB5 Q s p else 0),
      ← Finset.sum_filter]
  have hcut_diff : (s : ℝ) * cutWeight (logWeight Q) S₀ - (((upperPairsB5 n).card : ℕ) : ℝ) ≤
      (multigraphCutSize H_s S₀ : ℝ) := by
    rw [hcut_S0, Nat.cast_sum]
    have hcw : cutWeight (logWeight Q) S₀ =
        ∑ p ∈ (upperPairsB5 n).filter (fun p => (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀)),
          logWeight Q p.1 p.2 := by
      have hL : cutWeight (logWeight Q) S₀ =
          ∑ p : Fin n × Fin n,
            (if p.1 < p.2 ∧ (p.1 ∈ S₀ ↔ p.2 ∉ S₀) then logWeight Q p.1 p.2 else 0) :=
        (Fintype.sum_prod_type' (fun i j =>
          if i < j ∧ (i ∈ S₀ ↔ j ∉ S₀) then logWeight Q i j else 0)).symm
      have hR : (∑ p ∈ (upperPairsB5 n).filter (fun p => (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀)),
            logWeight Q p.1 p.2) =
          ∑ p : Fin n × Fin n,
            (if p.1 < p.2 ∧ ((p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀))
              then logWeight Q p.1 p.2 else 0) := by
        rw [Finset.sum_filter]
        dsimp only [upperPairsB5]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp_all
      rw [hL, hR]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      by_cases hij : i < j <;> by_cases hi : i ∈ S₀ <;> by_cases hj : j ∈ S₀ <;> simp [hij, hi, hj]
    rw [hcw]
    set C_edges := (upperPairsB5 n).filter (fun p => (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀))
    have hcard_le : ((C_edges.card : ℕ) : ℝ) ≤ (((upperPairsB5 n).card : ℕ) : ℝ) :=
      by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hsum_ge : (s : ℝ) * (∑ p ∈ C_edges, logWeight Q p.1 p.2) - ((C_edges.card : ℕ) : ℝ) ≤
        ∑ p ∈ C_edges, (multB5 Q s p : ℝ) := by
      rw [Finset.mul_sum, show ((C_edges.card : ℕ) : ℝ) = ∑ _ ∈ C_edges, (1 : ℝ) by simp,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have hlt := Nat.lt_floor_add_one ((s : ℝ) * logWeight Q p.1 p.2)
      change (s : ℝ) * logWeight Q p.1 p.2 - 1 ≤ (⌊(s : ℝ) * logWeight Q p.1 p.2⌋₊ : ℝ)
      linarith
    exact (sub_le_sub_left hcard_le _).trans hsum_ge
  have hS₀_sub : S₀.Nonempty ∧ S₀ ≠ Finset.univ := (Finset.mem_filter.mp hS₀_mem).2
  have hmin_le : Supplement.minCut (logWeight Q) ≤ cutWeight (logWeight Q) S₀ :=
    minCut_le_cutWeight_b5 (logWeight Q) S₀ hS₀_sub
  have hmc : (multigraphCutSize H_s S₀ : ℝ) = (multigraphMinCut hn H_s : ℝ) :=
    congrArg Nat.cast hS₀_eq.symm
  have hmin_mul : (s : ℝ) * Supplement.minCut (logWeight Q) ≤ (s : ℝ) * cutWeight (logWeight Q) S₀ :=
    mul_le_mul_of_nonneg_left hmin_le hsR_pos.le
  exact (sub_le_sub_right hmin_mul _).trans (hcut_diff.trans (hmc ▸ hlog_ge))

theorem thm_B_5 {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q) :
    Real.logb 2 (Supplement.tensorAsymptoticSubrank hn (wt K Q)) = Supplement.minCut (logWeight Q) := by
  have hupper := log_asymptoticSubrank_wt_le_minCut (K := K) hn hQ
  refine le_antisymm hupper (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨s, hs_gt⟩ := exists_nat_gt ((((upperPairsB5 n).card : ℕ) : ℝ) / ε + 1)
  have hs1 : 1 ≤ s := by
    have : 0 ≤ (((upperPairsB5 n).card : ℕ) : ℝ) / ε := by positivity
    exact_mod_cast (show (1 : ℝ) < (s : ℝ) by linarith).le
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have h1 := thm_B_5_approx (K := K) hn Q hQ hs1
  have herr_lt : (((upperPairsB5 n).card : ℕ) : ℝ) < (s : ℝ) * ε := by
    have hmul := mul_lt_mul_of_pos_right hs_gt hε
    field_simp at hmul; linarith
  nlinarith

end GTCPB5

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : GraphTensorCP.IsDimMatrix Q) :
    Real.logb 2 (GraphTensorCP.Supplement.tensorAsymptoticSubrank hn (GraphTensorCP.wt K Q)) =
      GraphTensorCP.Supplement.minCut (GraphTensorCP.logWeight Q) :=
  GTCPB5.thm_B_5 hn Q hQ

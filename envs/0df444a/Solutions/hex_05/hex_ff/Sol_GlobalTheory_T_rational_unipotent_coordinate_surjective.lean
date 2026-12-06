-- Prove2me | solution 1 for GlobalTheory.T.rational_unipotent_coordinate_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:04:22.201992+00:00
-- url     : https://prove2.me/submissions/5921801d-1d9f-4140-8b5a-ba0355f84831

import Mathlib
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjectiveStatement
import Theorems.hex_2b.hex_db.Thm_GlobalTheory_ThK_UnipDom_RatPt_eichM_mulVec
import Theorems.hex_08.hex_89.Thm_GlobalTheory_ThK_UnipDom_RatPt_eich_form
import Theorems.hex_9c.hex_04.Thm_GlobalTheory_ThK_UnipDom_RatPt_eich_neg
import Theorems.hex_ef.hex_3b.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_add_left
import Theorems.hex_9e.hex_92.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_neg_right
import Theorems.hex_ba.hex_06.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_smul_left
import Theorems.hex_11.hex_e4.Thm_GlobalTheory_ThK_UnipDom_RatPt_invol_of_cm
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_ThK_UnipDom_RatPt_ug_of_form
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
lemma vecMul_eq_zero_of_skew {σ : E →ₐ[F] E} {B : Base F E} {n r s : ℕ} {X : Spc F E n} (hX : X.IsSkew σ B r s)
    (v : Fin n → E) (hv : v ᵥ* X.J = 0) : v = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  have hmem : ∀ k : E, k • v ∈ X.L := by
    intro k
    rw [hX.dual]
    intro z _ o
    have : fm σ X.J (k • v) z = 0 := by
      simp only [GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form, smul_dotProduct, Matrix.dotProduct_mulVec v, hv, zero_dotProduct, smul_zero]
    rw [this, mul_zero, map_zero]; exact isIntegral_zero
  haveI := hX.lat
  have hfg : X.L.FG := Submodule.IsLattice.fg (A := E)
  let π : (Fin n → E) →ₗ[𝓞 E] E := LinearMap.proj i
  have htop : X.L.map π = ⊤ := by
    rw [eq_top_iff]; intro e _
    refine ⟨(e / v i) • v, hmem _, ?_⟩
    simp [π, div_mul_cancel₀ _ hi]
  haveI : Module.Finite (𝓞 E) E := Module.finite_def.2 (htop ▸ hfg.map π)
  exact RingOfIntegers.not_isField E
    ((Algebra.IsIntegral.isField_iff_isField (IsFractionRing.injective (𝓞 E) E)).2 (Field.toIsField E))
end GlobalTheory.ThK.UnipDom.RatPt
end
end
section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
lemma exists_sol {σ : E →ₐ[F] E} {B : Base F E} {d d₁ r s i₀ i₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁}
    {H' : Plane E d d₁} (hW : W.IsSkew σ B r s) (hH : H'.IsAdapted σ B W W₁ i₀ i₁) (α : Fin d₁ → E) :
    ∃ t : Fin d → E, (∀ k, (H'.ι *ᵥ Pi.single k 1) ⬝ᵥ (W.J *ᵥ t) = α k) ∧ H'.x ⬝ᵥ (W.J *ᵥ t) = 0 := by
  let vs : Fin d₁ ⊕ Fin 2 → Fin d → E := Sum.elim (fun k => H'.ι *ᵥ Pi.single k 1) ![H'.x, H'.y]
  let A : Matrix (Fin d₁ ⊕ Fin 2) (Fin d) E := Matrix.of fun r => vs r ᵥ* W.J
  have hA : ∀ r t, (A *ᵥ t) r = vs r ⬝ᵥ (W.J *ᵥ t) := by
    intro r t
    simp only [A, Matrix.mulVec, Matrix.of_apply, Matrix.dotProduct_mulVec]
  have hJu : IsUnit W.J := Matrix.vecMul_injective_iff_isUnit.1 (fun a b hab => by
      have := vecMul_eq_zero_of_skew hW (a - b) (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 hab)
      exact sub_eq_zero.1 this)
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have hr : ∀ r, vs r ⬝ᵥ (W.J *ᵥ t) = 0 := fun r => by
      rw [← hA]; rw [Matrix.mulVecLin_apply] at ht; rw [ht]; rfl
    set q := W.J *ᵥ t with hqdef
    have hι : q ᵥ* H'.ι = 0 := by
      ext k
      have := hr (Sum.inl k)
      simp only [vs, Sum.elim_inl, Matrix.mulVec_single_one] at this
      rw [dotProduct_comm] at this
      exact this
    have hx0 : H'.x ⬝ᵥ q = 0 := hr (Sum.inr 0)
    have hy0 : H'.y ⬝ᵥ q = 0 := hr (Sum.inr 1)
    have hL : ∀ z ∈ W.L, z ⬝ᵥ q = 0 := by
      intro z hz
      obtain ⟨a, b, u, -, -, -, rfl⟩ := hH.split z hz
      rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx0, hy0, dotProduct_comm (H'.ι *ᵥ u),
        Matrix.dotProduct_mulVec, hι]
      simp
    have hall : ∀ z, z ⬝ᵥ q = 0 := by
      intro z
      have hz : z ∈ Submodule.span E (W.L : Set (Fin d → E)) := by
        haveI := hW.lat; rw [Submodule.IsLattice.span_eq_top]; trivial
      induction hz using Submodule.span_induction with
      | mem z hz => exact hL z hz
      | zero => simp
      | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
      | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
    have hq : q = 0 := funext fun i => by simpa using hall (Pi.single i 1)
    exact (Matrix.mulVec_injective_iff_isUnit.2 hJu) (by rw [← hqdef, hq, Matrix.mulVec_zero])
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hH.rank])).1 hinj
  obtain ⟨t, ht⟩ := hsurj (Sum.elim α 0)
  refine ⟨t, fun k => ?_, ?_⟩
  · have := congrFun ht (Sum.inl k)
    rw [Matrix.mulVecLin_apply, hA] at this
    simpa [vs] using this
  · have := congrFun ht (Sum.inr 0)
    rw [Matrix.mulVecLin_apply, hA] at this
    simpa [vs] using this
end GlobalTheory.ThK.UnipDom.RatPt
end
end
section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.RatPt
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
theorem exists_unip_rat_coA : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ α : Fin d₁ → E, ∃ γ ∈ unip σ W H', γ ∈ ratU σ W.J ∧ coA σ W.J H' γ = fun j => inclR (F := F) (AF F) (α j) := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' r s i₀ i₁ hcm hW hH α
  have hσ := invol_of_cm hcm
  have hJ := hW.skew
  obtain ⟨t, ht, htx⟩ := exists_sol hW hH α
  set w : Fin d → E := fun i => σ (t i) with hw
  have hσw : (fun i => σ (w i)) = t := funext fun i => hσ _
  have hfw : ∀ v, fm σ W.J v w = v ⬝ᵥ (W.J *ᵥ t) := fun v => by
    simp only [GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form, hσw]
  have hxw : fm σ W.J H'.x w = 0 := by rw [hfw]; exact htx
  have hxx := hH.xx
  have hxw' : fm σ W.J H'.x (-w) = 0 := by rw [fm_neg_right, hxw, neg_zero]
  set M := eichM σ W.J H'.x w with hMdef
  set M' := eichM σ W.J H'.x (-w) with hM'def
  have hMM' : M * M' = 1 := by
    apply Matrix.ext_of_mulVec_single; intro i
    rw [← Matrix.mulVec_mulVec, hMdef, hM'def, eichM_mulVec, eichM_mulVec, Matrix.one_mulVec, eich_neg hσ hJ hxx hxw]
  have hM'M : M' * M = 1 := by
    apply Matrix.ext_of_mulVec_single; intro i
    have := eich_neg hσ hJ hxx hxw' (Pi.single i 1)
    rw [neg_neg] at this
    rw [← Matrix.mulVec_mulVec, hMdef, hM'def, eichM_mulVec, eichM_mulVec, Matrix.one_mulVec, this]
  let γE : GL (Fin d) E := ⟨M, M', hMM', hM'M⟩
  have hug : Mᵀ * W.J * M.map σ = W.J :=
    ug_of_form M (fun v u => by rw [hMdef, eichM_mulVec, eichM_mulVec, eich_form hσ hJ hxx hxw])
  let f : E →+* AE F E := inclR (F := F) (AF F)
  have hcA : ∀ e, cA σ (f e) = f (σ e) := fun e => by
    simp [f, cA, inclR]
  have hmv : ∀ (N : Matrix (Fin d) (Fin d) E) (v : Fin d → E), N.map f *ᵥ incV F v = incV F (N *ᵥ v) :=
    fun N v => funext fun i => (RingHom.map_mulVec f N v i).symm
  have hmem : Matrix.GeneralLinearGroup.map f γE ∈ UG (cA σ) (incM F W.J) := by
    show (M.map f)ᵀ * W.J.map f * (M.map f).map (cA σ) = W.J.map f
    rw [Matrix.map_map, show (⇑(cA σ) ∘ ⇑f) = ⇑f ∘ ⇑σ from funext hcA, ← Matrix.map_map, ← Matrix.transpose_map,
      ← Matrix.map_mul, ← Matrix.map_mul, hug]
  have hMx : M *ᵥ H'.x = H'.x := by
    rw [hMdef, eichM_mulVec]; simp [eich, hxw, hxx]
  have hMι : ∀ k, M *ᵥ (H'.ι *ᵥ Pi.single k 1) = H'.ι *ᵥ Pi.single k 1 + α k • H'.x := by
    intro k
    rw [hMdef, eichM_mulVec]
    have h1 : fm σ W.J (H'.ι *ᵥ Pi.single k 1) w = α k := by rw [hfw]; exact ht k
    have h2 : fm σ W.J (H'.ι *ᵥ Pi.single k 1) H'.x = 0 := (hH.orth _).1
    simp only [eich, h1, h2, zero_smul, add_zero, mul_zero]
  have hMιm : M * H'.ι = H'.ι + Matrix.vecMulVec H'.x α := by
    apply Matrix.ext_of_mulVec_single; intro k
    rw [← Matrix.mulVec_mulVec, hMι, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, dotProduct_single_one]
    ext i; simp [MulOpposite.smul_eq_mul_unop, mul_comm]
  refine ⟨⟨_, hmem⟩, Subgroup.subset_closure ⟨?_, ?_⟩, Subgroup.mem_subgroupOf.2 ⟨γE, rfl⟩, ?_⟩
  · show M.map f *ᵥ incV F H'.x = incV F H'.x
    rw [hmv, hMx]
  · intro z
    refine ⟨incV F α ⬝ᵥ z, ?_⟩
    show M.map f *ᵥ (H'.ι.map f *ᵥ z) = H'.ι.map f *ᵥ z + (incV F α ⬝ᵥ z) • incV F H'.x
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hMιm, Matrix.map_add _ (map_add f), Matrix.add_mulVec]
    congr 1
    have hvv : (Matrix.vecMulVec H'.x α).map f = Matrix.vecMulVec (incV F H'.x) (incV F α) := by
      ext i j; simp [Matrix.vecMulVec, incV, f]
    rw [hvv, Matrix.vecMulVec_mulVec]
    ext i; simp [MulOpposite.smul_eq_mul_unop, mul_comm]
  · funext j
    show fA σ W.J (M.map f *ᵥ (H'.ι.map f *ᵥ Pi.single j 1)) (incV F H'.y) = f (α j)
    have hcol : H'.ι.map f *ᵥ Pi.single j 1 = incV F (H'.ι *ᵥ Pi.single j 1) := by
      rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]; rfl
    have hfA : ∀ v u : Fin d → E, fA σ W.J (incV F v) (incV F u) = f (fm σ W.J v u) := by
      intro v u
      simp only [fA, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form]
      rw [show (fun i => cA σ (incV F u i)) = incV F (fun i => σ (u i)) from funext fun i => hcA (u i)]
      rw [show incM F W.J = W.J.map f from rfl, hmv, RingHom.map_dotProduct]
      rfl
    rw [hcol, hmv, hMι, hfA, fm_add_left, fm_smul_left, (hH.orth _).2, hH.xy]
    simp
end GlobalTheory.ThK.UnipDom.RatPt
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ α : Fin d₁ → E, ∃ γ ∈ unip σ W H', γ ∈ ratU σ W.J ∧ coA σ W.J H' γ = fun j => inclR (F := F) (AF F) (α j) := by
  first | exact @GlobalTheory.ThK.UnipDom.RatPt.exists_unip_rat_coA | exact GlobalTheory.ThK.UnipDom.RatPt.exists_unip_rat_coA | (intros; apply GlobalTheory.ThK.UnipDom.RatPt.exists_unip_rat_coA <;> assumption)

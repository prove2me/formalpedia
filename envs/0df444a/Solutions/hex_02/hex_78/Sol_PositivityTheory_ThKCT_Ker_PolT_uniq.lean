-- Prove2me | solution 1 for PositivityTheory.ThKCT.Ker.PolT.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:11.70216+00:00
-- url     : https://prove2.me/submissions/ab652b62-a84e-4ab1-8890-0d3f7de0dc08

import Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {H : Plane E n n₁} {H' : Plane E d d₁} {ε ε' : ℤ}
variable {M : Model σ X W} {M₁ : Model σ X₁ W₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
variable {T : Type} [AddCommGroup T] [Module E T] [Module F T] [IsScalarTower F E T] {ι : Matrix (Fin n) (Fin n₁) E}
  {ι' : Matrix (Fin d) (Fin d₁) E} {I : Set (Ten F E n d)} {U : T →ₗ[E] Matrix (Fin n) (Fin d) E}
namespace PositivityTheory.ThKCT.Ker
namespace PolT
theorem _root_.solution (hP : PolT σ X W X₁ W₁ ι ι' I U) (hE : EvUniq) (hB : B.IsGood σ) (hM : M.IsGood B.ψ) (hM₁ : M₁.IsGood B.ψ)
    {e'} (he : IsEv B M M₁ ι ι' I e) (he' : IsEv B M M₁ ι ι' I e') : ∃ c : ℂ, c ≠ 0 ∧ ∀ Φ ∈ schA F _, e' Φ = c • e Φ := by
  obtain ⟨m, b, z, hP⟩ := hP
  exact hE F E σ B n d n₁ d₁ X W X₁ W₁ M M₁ hB hM hM₁ ι ι' I e e' he he' m _ z hP
end PolT
end PositivityTheory.ThKCT.Ker

-- Prove2me | Definitions.hex_2c.hex_62.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkNum
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkNum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:45:14.26598+00:00
-- url     : https://prove2.me/theorems/2c62725f-a0e5-5f14-aa34-f65ebe40d1eb
-- title:
--   Link Num
-- statement:
--   Definitions and structural lemmas for Link Num, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/LinkNum.lean

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CmNumbersLink
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.abelian₂
open NumberField Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.L2.LamCM
variable {D : D7}
def LamCMAt (B : WeightFamilies.Prov D) (j : ℕ) (ka : WeightFamilies.Wt D j) (F : B.Cusp j ka) (La logOm Rr : ℝ)
    (g n : ℕ) (V : Type) [Fintype V] (μ : V →₀ ℕ) : Prop :=
  ∃ (K₁ : Type) (_ : Field K₁) (_ : NumberField K₁) (_ : Algebra B.KO K₁) (abelian₂ : MLine K₁) (ℓ : Fin g → MLine K₁)
    (de : MLine K₁) (c : V → Fin g) (G : MvPolynomial V K₁),
    CMNumbers0 abelian₂ ℓ de La logOm ∧ MvPolynomial.coeff μ G ≠ 0 ∧ MvPolynomial.coeff μ G ∈ (lineNN de ℓ c μ n).I ∧
    ∀ (σ : K₁ →+* ℂ) (z : V → ℂ), (∀ v, ‖z v‖ * (ℓ (c v)).n σ ≤ 1) →
      ‖MvPolynomial.eval z (MvPolynomial.map σ G)‖ * de.n σ ^ n ≤
        B.supN j ka (σ.comp (algebraMap B.KO K₁)) F * Rr ^ (∑ v, μ v)
end Formalism.L2.Pj.abelian₂



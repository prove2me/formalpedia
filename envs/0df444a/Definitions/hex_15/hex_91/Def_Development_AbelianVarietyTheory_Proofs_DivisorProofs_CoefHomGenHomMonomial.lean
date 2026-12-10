-- Prove2me | Definitions.hex_15.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefHomGenHomMonomial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefHomGenHomMonomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:46:44.448523+00:00
-- url     : https://prove2.me/theorems/159118b0-9f88-503c-a8ba-d56039c86cab
-- title:
--   Coef Hom Gen Hom Monomial
-- statement:
--   Definitions and structural lemmas for Coef Hom Gen Hom Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefHomGenHomMonomial.lean

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_26.hex_31.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_weight
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWt
namespace GlobalTheory.HighWtEmb
variable (O : Type) [CommRing O] (N : ℕ)
def genHom : MvPolynomial (Fin N × Fin N) O →ₐ[O] MvPolynomial (Fin N × Fin N) (MvPolynomial (Fin N × Fin N) O) :=
  aeval (fun v : Fin N × Fin N => ∑ b : Fin N, X (v.1, b) * C (X (b, v.2)))
section Weights
variable {O N} {M : Type} [AddCommMonoid M] (wx u : Fin N × Fin N → M)
def CoefHom (G : MvPolynomial (Fin N × Fin N) (MvPolynomial (Fin N × Fin N) O)) (e : M) : Prop :=
  ∀ m, IsWeightedHomogeneous wx (coeff m G) (Finsupp.weight u m + e)
end Weights
def expSet (ν : Fin N → ℕ) : Finset (Fin N × Fin N →₀ ℕ) := Finset.finsuppAntidiag Finset.univ (∑ a, ν a)
def extHom {Z : Type} (β : MvPolynomial (Fin N × Fin N) O →ₐ[O] MvPolynomial Z O) :
    MvPolynomial (Fin N × Fin N) (MvPolynomial (Fin N × Fin N) O) →+* MvPolynomial Z (MvPolynomial (Fin N × Fin N) O) :=
  eval₂Hom C fun v => map C (β (X v))
def unitHom (Z : Type) : MvPolynomial (Fin N × Fin N) O →ₐ[O] MvPolynomial Z O := aeval fun v => if v.1 = v.2 then 1 else 0
def elemHom (l j : Fin N) : MvPolynomial (Fin N × Fin N) O →ₐ[O] MvPolynomial (Option (Fin N × Fin N)) O :=
  aeval fun v => (if v.1 = v.2 then 1 else 0) + if v = (l, j) then X none else 0
end GlobalTheory.HighWtEmb
end



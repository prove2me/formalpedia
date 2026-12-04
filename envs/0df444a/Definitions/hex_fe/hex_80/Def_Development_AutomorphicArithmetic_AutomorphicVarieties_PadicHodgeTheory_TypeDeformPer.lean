-- Prove2me | Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:59:38.21+00:00
-- url     : https://prove2.me/theorems/fe801cf6-b00d-584f-95d1-3e2064d064ee
-- title:
--   Type Deform Per
-- statement:
--   Definitions and structural lemmas for Type Deform Per, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
namespace UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
section Mem
variable {G A V : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] A V]
end Mem
section Generic
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (L : Type) [Field L] [Algebra Qp L] [Algebra L LL] [Module L V] [IsScalarTower L LL V]
    [IsScalarTower Qp L V] (ρ : Representation LL G V) [FiniteDimensional L LL]
open GlobalTheory.BKRightExact
end Generic
section Rat
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
  {V V' : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V] [FiniteDimensional LL V]
  [AddCommGroup V'] [Module LL V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL V'] [FiniteDimensional LL V']
end Rat
section Lift
variable {E B V V' : Type} [Field E] [CommRing B] [Algebra ℚ_[l] E] [Algebra ℚ_[l] B] [Algebra E B]
  [IsScalarTower ℚ_[l] E B] [Module.Finite E B] {π : B →ₐ[E] E} (hπ : ∀ a, π a = 0 → IsNilpotent a)
  [AddCommGroup V] [Module B V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] B V] [FiniteDimensional ℚ_[l] V]
  [AddCommGroup V'] [Module E V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] E V'] [FiniteDimensional ℚ_[l] V']
  {p : V →ₗ[ℚ_[l]] V'} {Λ : (B →ₗ[E] E) → V →ₗ[ℚ_[l]] V'} (hV : Red π p Λ)
  {K : FinExt l} (ρ : Representation B ↥(GK K) V) (ρ' : Representation E ↥(GK K) V')
  (hρ : ∀ g x, p (ρ g x) = ρ' g (p x))
include hπ hV hρ
end Lift
end UpperTheory.V.Loc.Thick



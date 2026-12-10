-- Prove2me | solution 1 for GlobalTheory.LocM.At.phiAt_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:14:51.15606+00:00
-- url     : https://prove2.me/submissions/93d56b8b-e8f3-4a4b-a066-c8ae6cb2ea34

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Theorems.hex_1a.hex_77.Thm_GlobalTheory_LocM_InvFun_LinearOn_eval_eq_sum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
namespace GlobalTheory.LocM
namespace At
theorem _root_.solution (ct : At S κ p) (φ : ct.PL) {Z : ct.Mdl} (y : ct.Pt Z) {X : Type} [AddCommGroup X]
    [Module (𝓞 D.host.E) X] [Module.Finite (𝓞 D.host.E) X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
    (h : φ.φ.LinearOn γ) {r : X →ₗ[𝓞 D.host.E] ct.Ylat y} (hr : Function.Surjective r) {c : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hB : ∀ a b, (ct.dat y).beta (r a) (r b) = ∑ i, c i * (γ i a b : ℝ)) :
    ct.phiAt φ y = ∑ i, c i * φ.φ.evalZ (γ i) := h.eval_eq_sum hr hc hB
end At
end GlobalTheory.LocM

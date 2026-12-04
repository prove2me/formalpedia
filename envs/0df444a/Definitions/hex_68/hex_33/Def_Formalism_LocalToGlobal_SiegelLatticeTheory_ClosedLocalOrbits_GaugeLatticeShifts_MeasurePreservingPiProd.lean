-- Prove2me | Definitions.hex_68.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurePreservingPiProd
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurePreservingPiProd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:22:09.13366+00:00
-- url     : https://prove2.me/theorems/6833429b-4822-5d91-8c05-6bda27bb6a7c
-- title:
--   Measure Preserving Pi Prod
-- statement:
--   Definitions and structural lemmas for Measure Preserving Pi Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MeasurePreservingPiProd.lean

import Mathlib
import Definitions.hex_ff.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PiMapMulRight
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped ENNReal
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
instance sf2 : SigmaFinite ((2 : ℝ≥0∞) • (volume : Measure ℂ)) := by
  rw [← ENNReal.coe_ofNat, ← ENNReal.smul_def]
  infer_instance
section PiProd
variable {ι : Type} [Fintype ι] {α β : ι → Type} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
def piProdEquiv : ((i : ι) → α i × β i) ≃ᵐ ((i : ι) → α i) × ((i : ι) → β i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv x := rfl
  right_inv p := rfl
  measurable_toFun := (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
end PiProd
section Loc
variable {n r : ℕ}
def nuLoc (k : ℕ) (T T' C : ℝ) : Measure (Fin (r + 1) → ℂ) :=
  ((dcLoc (r := r)).restrict (GoodLoc (r := r) T T')).withDensity (fun c => ENNReal.ofReal (C * wtLoc k T T' c))
instance (k : ℕ) (T T' C : ℝ) : SigmaFinite (nuLoc (r := r) k T T' C) := by
  unfold nuLoc dcLoc
  exact SigmaFinite.withDensity_ofReal _
variable (ε : Fin n → Bool)
def phiLoc (h : (Fin (r + 1) → ℂ) → Formalism.REAL.UJ ε) (x : (Fin (r + 1) → ℂ) × (Formalism.REAL.UJ ε × Formalism.REAL.UJ ε)) :
    Formalism.REAL.UJ ε :=
  x.2.1 * h x.1 * x.2.2⁻¹
end Loc
end Formalism.L2.SG.RealObj.InfCut.ProductExactness



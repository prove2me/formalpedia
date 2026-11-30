-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.poly_Mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:50.021403+00:00
-- url     : https://prove2.me/submissions/dcd80964-f806-4a2b-ab98-f2a2d89bb288

import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_c1.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_OmegaStar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution {r : K} (h1 : r ≠ 0) (h2 : 2 + r ≠ 0) (hr : r ^ 2 = 2 + τ) {a : Etau K τ} (ha : a = ω ∨ a = star ω) (x : K × Etau K τ) :
    Mu (r⁻¹ • (1 + a)) x = r⁻¹ • (x + Mu a x) - (r * (2 + r))⁻¹ • (Mu a (Mu a x) - (r ^ 2 - 2) • Mu a x + x) := by
  have hτ : τ = r ^ 2 - 2 := by linear_combination -hr
  subst hτ
  rcases ha with rfl | rfl <;> ext <;> simp [Mu] <;> field_simp <;> ring
end UpperTheory.V.Z.Sym.Loc.CP

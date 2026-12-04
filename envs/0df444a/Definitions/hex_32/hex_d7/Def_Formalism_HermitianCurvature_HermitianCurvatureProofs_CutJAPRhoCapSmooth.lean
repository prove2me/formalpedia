-- Prove2me | Definitions.hex_32.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCapSmooth
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCapSmooth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:10.314927+00:00
-- url     : https://prove2.me/theorems/32d76bb6-9798-5e99-81c2-a11b49a567b2
-- title:
--   Cut JAPRho Cap Smooth
-- statement:
--   Definitions and structural lemmas for Cut JAPRho Cap Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoCapSmooth.lean

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Theorems.hex_74.hex_d8.Thm_Formalism_FourierDecayAlt_P_LieListProducts_gl_comb
import Theorems.hex_90.hex_3a.Thm_Formalism_FourierDecayAlt_P_LieListProducts_lie_zero
import Theorems.hex_76.hex_d4.Thm_Formalism_FourierDecayAlt_P_elementary_lie_elements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CapSm
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp]
def glW (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (hπ : Qr.IsRepW k r z π) :
    Submodule ℂ (Mx k r) where
  carrier := {Z | Qr.InGlW k r z Z}
  add_mem' := fun {Z Z'} hZ hZ' => (elementary_lie_elements Wp k r z π hπ Z Z' hZ hZ').1.1
  zero_mem' := by
    have h := LieListProducts.gl_comb (LieListProducts.lie_zero (k := k) (r := r) (z := z)) (LieListProducts.lie_zero (k := k) (r := r) (z := z))
    simpa using h
  smul_mem' := fun c Z hZ => ((elementary_lie_elements Wp k r z π hπ Z Z hZ hZ).2.1 c).1
def ecL (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (hπ : Qr.IsRepW k r z π) :
    glW k r z π hπ →ₗ[ℂ] (Wp →L[ℂ] Wp) where
  toFun Z := QrD.ecOp π Z.1
  map_add' Z Z' := (elementary_lie_elements Wp k r z π hπ Z.1 Z'.1 Z.2 Z'.2).1.2
  map_smul' c Z := ((elementary_lie_elements Wp k r z π hπ Z.1 Z.1 Z.2 Z.2).2.1 c).2
end CapSm
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut



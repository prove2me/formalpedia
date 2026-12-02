-- Prove2me | solution 1 for UnitaryProducts.PaperProof.transfer_same_projectors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:25.685311+00:00
-- url     : https://prove2.me/submissions/de144608-19a5-42b2-a7f8-de49757600af

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Theorems.hex_3d.hex_2c.Thm_UnitaryProducts_PaperProof_prop_transfer

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {P Q : 𝕄} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (U W : 𝕄) :
    |‖(1 - Q) * W * P‖ - ‖(1 - Q) * U * P‖| ≤ ‖W - U‖ := by
  simpa using prop_transfer (U := U) (W := W) hP hQ hP hQ
    (show (1 : 𝕄) ∈ unitary 𝕄 from one_mem _) (one_mem _)
    (Commute.one_left Q) (Commute.one_left P)
end UnitaryProducts.PaperProof

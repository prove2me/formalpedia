-- Prove2me | solution 2 for BSLambda.Construction.cert_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:56.649377+00:00
-- url     : https://prove2.me/submissions/dec0f977-f434-458e-8e89-8118dc7e0700

module
public import Definitions.hex_6b.hex_37.Def_LeanPool_BlockSpectralSensitivity_Defs_Sensitivity
public import Definitions.hex_fc.hex_b9.Def_LeanPool_BlockSpectralSensitivity_Defs_Subcube
public import Definitions.hex_36.hex_2f.Def_LeanPool_BlockSpectralSensitivity_Defs_Tournament
public import Definitions.hex_3a.hex_ec.Def_LeanPool_BlockSpectralSensitivity_Construction_Basic
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.Construction
variable {ι : Type*} {r : ℕ}
variable [DecidableEq ι]
variable {Arc : ι → ι → Bool} {γ : ι → ι → Fin r} {i j : ι} {v : Coord ι r} {b : Bool}
theorem solution :
    cert Arc γ i v = if v.1 = i then some true
      else if Arc i v.1 ∧ v.2 = γ i v.1 then some false else none := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)

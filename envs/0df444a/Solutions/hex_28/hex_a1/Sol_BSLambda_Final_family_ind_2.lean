-- Prove2me | solution 2 for BSLambda.Final.family_ind
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:04.583611+00:00
-- url     : https://prove2.me/submissions/61094254-d1c4-48b8-9e2c-c04c67d38f30

module
public import Definitions.hex_18.hex_85.Def_LeanPool_BlockSpectralSensitivity_Spectral_CertUnion
public import Definitions.hex_76.hex_93.Def_LeanPool_BlockSpectralSensitivity_Paley_Tournament
public import Definitions.hex_29.hex_e4.Def_LeanPool_BlockSpectralSensitivity_Construction_Conflict
public import Definitions.hex_31.hex_4c.Def_LeanPool_BlockSpectralSensitivity_Construction_BlockSens
public import Definitions.hex_1d.hex_7c.Def_LeanPool_BlockSpectralSensitivity_LLL_GateExists
public import Definitions.hex_f1.hex_08.Def_LeanPool_BlockSpectralSensitivity_Spectral_Multiplicative
public import Definitions.hex_55.hex_5e.Def_LeanPool_BlockSpectralSensitivity_Main
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.Final
open Construction
variable {γ : Idx → Idx → Fin r}
theorem solution (h₁ : ListOne γ) (h₂ : ListTwo γ) : (family γ h₁ h₂).ind = ind Arc γ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

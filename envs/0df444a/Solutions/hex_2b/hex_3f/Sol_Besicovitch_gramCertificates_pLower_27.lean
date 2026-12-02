-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_27
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:29.614523+00:00
-- url     : https://prove2.me/submissions/c9ef1955-c35d-447d-a4f8-649098ba856f

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 27).pLower = 3 / 5 := rfl
end Besicovitch

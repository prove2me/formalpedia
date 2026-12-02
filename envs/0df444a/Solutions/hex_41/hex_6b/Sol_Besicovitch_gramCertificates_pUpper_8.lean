-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:03.55801+00:00
-- url     : https://prove2.me/submissions/26274b40-c0b6-4bac-a76f-cc7ade252c9a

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
    (gramCertificates 8).pUpper = 3 / 5 := rfl
end Besicovitch

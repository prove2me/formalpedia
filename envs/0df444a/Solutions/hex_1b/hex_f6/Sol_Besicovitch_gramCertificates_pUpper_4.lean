-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:15.273464+00:00
-- url     : https://prove2.me/submissions/1d20b7f0-5e2d-4f00-b605-3ad05013a2c2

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
    (gramCertificates 4).pUpper = 1 / 2 := rfl
end Besicovitch

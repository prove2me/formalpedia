-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_13
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:02.612398+00:00
-- url     : https://prove2.me/submissions/2cf9db51-8089-45c7-b329-19243aa9db50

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
    (gramCertificates 13).pUpper = 7 / 10 := rfl
end Besicovitch

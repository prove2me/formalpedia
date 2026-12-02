-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:40.962766+00:00
-- url     : https://prove2.me/submissions/7d465391-ac02-439d-bf95-20ead76dba89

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
    (gramCertificates 6).pUpper = 1 / 2 := rfl
end Besicovitch

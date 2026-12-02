-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:49.12515+00:00
-- url     : https://prove2.me/submissions/e5edb94b-8753-41f2-b0b4-b4ef6ab81c0b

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
    (gramCertificates 2).pUpper = 1 / 2 := rfl
end Besicovitch

-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_18
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:05.658626+00:00
-- url     : https://prove2.me/submissions/b47f3b9b-c97a-45a5-80d5-1f713fbe8be9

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
    (gramCertificates 18).wUpper = 4 / 5 := rfl
end Besicovitch

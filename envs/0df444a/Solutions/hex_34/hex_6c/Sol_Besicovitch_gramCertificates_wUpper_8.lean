-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:07.126972+00:00
-- url     : https://prove2.me/submissions/6a11f9ae-6dc4-4d13-a4ea-0723f8d0bb70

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
    (gramCertificates 8).wUpper = 7 / 10 := rfl
end Besicovitch

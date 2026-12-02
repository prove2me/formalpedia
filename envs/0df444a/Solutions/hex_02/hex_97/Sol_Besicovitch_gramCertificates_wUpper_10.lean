-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_10
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:32.647124+00:00
-- url     : https://prove2.me/submissions/e93e6d4b-e0e8-41dc-aaa5-cc6e758047ae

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
    (gramCertificates 10).wUpper = 4 / 5 := rfl
end Besicovitch

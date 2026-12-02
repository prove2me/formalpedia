-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_13
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:13.757812+00:00
-- url     : https://prove2.me/submissions/b0bdd924-52e9-413c-bf37-7cff6eed0966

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
    (gramCertificates 13).wUpper = 3 / 4 := rfl
end Besicovitch

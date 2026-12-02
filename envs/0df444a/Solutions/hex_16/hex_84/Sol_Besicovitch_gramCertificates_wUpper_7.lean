-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:59.771915+00:00
-- url     : https://prove2.me/submissions/482a9a69-3682-4c3c-b08f-a91fd1c11898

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
    (gramCertificates 7).wUpper = 3 / 5 := rfl
end Besicovitch

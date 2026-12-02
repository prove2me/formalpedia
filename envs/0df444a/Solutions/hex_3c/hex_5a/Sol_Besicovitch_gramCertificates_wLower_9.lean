-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:21.507279+00:00
-- url     : https://prove2.me/submissions/97bdb33f-b5b5-4d94-b6fa-46d5c6317899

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
    (gramCertificates 9).wLower = 7 / 10 := rfl
end Besicovitch

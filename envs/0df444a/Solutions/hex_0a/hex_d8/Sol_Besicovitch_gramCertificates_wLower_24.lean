-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_24
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:03.7332+00:00
-- url     : https://prove2.me/submissions/9e423dd6-4bad-4c6a-a9f9-f8627f4093e2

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
    (gramCertificates 24).wLower = 4 / 5 := rfl
end Besicovitch

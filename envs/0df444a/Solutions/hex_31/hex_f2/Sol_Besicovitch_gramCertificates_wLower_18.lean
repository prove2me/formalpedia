-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_18
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:05.15791+00:00
-- url     : https://prove2.me/submissions/5fa6144d-5a7d-4da6-a2f5-9b6f3851e487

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
    (gramCertificates 18).wLower = 3 / 4 := rfl
end Besicovitch

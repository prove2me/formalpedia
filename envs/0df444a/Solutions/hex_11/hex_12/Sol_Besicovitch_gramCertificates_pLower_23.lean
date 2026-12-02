-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:43.10902+00:00
-- url     : https://prove2.me/submissions/f1576555-0c43-4e15-9cef-3540d6524f55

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
    (gramCertificates 23).pLower = 3 / 4 := rfl
end Besicovitch

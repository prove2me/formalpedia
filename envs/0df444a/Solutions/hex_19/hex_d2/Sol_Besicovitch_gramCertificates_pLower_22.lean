-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_22
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:37.522562+00:00
-- url     : https://prove2.me/submissions/bb12db9b-d5f4-4a4c-914a-ce01a8bf5ae4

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
    (gramCertificates 22).pLower = 3 / 4 := rfl
end Besicovitch

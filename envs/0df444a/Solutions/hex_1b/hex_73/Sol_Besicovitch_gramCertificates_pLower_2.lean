-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:48.53209+00:00
-- url     : https://prove2.me/submissions/5f537ad4-cb5c-4254-9e19-506eca72a15d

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
    (gramCertificates 2).pLower = 967 / 2500 := rfl
end Besicovitch

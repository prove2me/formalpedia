-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_29
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:56.371013+00:00
-- url     : https://prove2.me/submissions/c8c50c86-a94b-41f6-b96b-307c3016add3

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
    (gramCertificates 29).wLower = 13 / 20 := rfl
end Besicovitch

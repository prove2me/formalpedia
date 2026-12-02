-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_11
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:33.354842+00:00
-- url     : https://prove2.me/submissions/4d51a303-c1dc-4c00-9423-a2f2cc572990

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
    (gramCertificates 11).pLower = 1 / 2 := rfl
end Besicovitch

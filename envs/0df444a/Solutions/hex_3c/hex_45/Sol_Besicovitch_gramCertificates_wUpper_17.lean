-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:51.244825+00:00
-- url     : https://prove2.me/submissions/9f2c2dc7-13a5-41da-ab9e-b41c8894771a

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
    (gramCertificates 17).wUpper = 3 / 4 := rfl
end Besicovitch

-- Prove2me | solution 1 for KKP.zero_coordinate_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:05.316594+00:00
-- url     : https://prove2.me/submissions/36afb795-3516-45c6-842a-6cfea0174702

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    ((Finset.univ : Finset (Fin s)).filter fun x => x.val = 0).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨⟨0, hs⟩, ?_⟩
  ext x
  simp [Fin.ext_iff]
end KKP

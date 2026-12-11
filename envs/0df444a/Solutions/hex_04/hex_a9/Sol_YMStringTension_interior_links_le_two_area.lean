-- Prove2me | solution 1 for YMStringTension.interior_links_le_two_area
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:49:30.824808+00:00
-- url     : https://prove2.me/submissions/677a016d-8ca0-4400-af9e-782703298a07

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (eInt area : Nat) (h : 2 * eInt <= 4 * area) :
    eInt <= 2 * area := by omega

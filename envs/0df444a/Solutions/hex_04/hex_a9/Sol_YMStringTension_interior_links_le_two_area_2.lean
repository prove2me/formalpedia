-- Prove2me | solution 2 for YMStringTension.interior_links_le_two_area
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:52:55.033054+00:00
-- url     : https://prove2.me/submissions/f5230a43-f31f-4bd1-aea5-02c3816e1053

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (eInt area : Nat) (h : 2 * eInt <= 4 * area) :
    eInt <= 2 * area := by omega

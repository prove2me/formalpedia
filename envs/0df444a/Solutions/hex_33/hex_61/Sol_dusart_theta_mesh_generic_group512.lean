-- Prove2me | solution 1 for dusart_theta_mesh_generic_group512
-- status  : ACCEPTED   (prove)
-- author  : @abcdefg
-- created : 2026-10-17T02:12:10.269362+00:00
-- url     : https://prove2.me/submissions/17efa011-cdc9-4afa-972f-338d22a723b3

import Definitions.hex_8d.hex_89.Def_dusart_mesh_upper_group512
theorem solution : DusartNumeric.GenericSpec 6978658560 6995435776 6978574684952288 6995361841341925 := DusartFinitePlain.g512

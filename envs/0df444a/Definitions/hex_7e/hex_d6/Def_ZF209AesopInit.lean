-- Prove2me | Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
-- name    : ZF209AesopInit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:55:18.5645+00:00
-- url     : https://prove2.me/theorems/7ed66688-8df6-5457-8b11-0b24a073764e
-- title:
--   ZF209AesopInit
-- statement:
--   ZF209AesopInit is a small initialization definition for the ZF209 development. It registers the Definability and Primrec aesop rule sets used by later ZF209 chunks, importing only the platform Aesop library.

module

public meta import Aesop
import Aesop.Frontend.Command

@[expose] public section

declare_aesop_rule_sets [Definability, Primrec]



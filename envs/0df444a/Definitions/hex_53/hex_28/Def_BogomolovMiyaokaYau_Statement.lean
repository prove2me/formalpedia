-- Prove2me | Definitions.hex_53.hex_28.Def_BogomolovMiyaokaYau_Statement
-- name    : BogomolovMiyaokaYau_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:05:17.893476+00:00
-- url     : https://prove2.me/theorems/53284ae0-7c4f-5299-b2b5-0aa107e8c2e6
-- title:
--   Bogomolov Miyaoka Yau type statement (combined)
-- statement:
--   The conjunction of computable bounds together with identities for sections, degrees, nodes, ranks, fibres, and the existence of a global model.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:320

import Mathlib
import Definitions.hex_b8.hex_04.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ComputableBounds
import Definitions.hex_93.hex_2a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_DegreeIdentities
import Definitions.hex_1a.hex_7a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_FibreIdentities
import Definitions.hex_2d.hex_ae.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalModel
import Definitions.hex_d3.hex_56.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_NodeIdentities
import Definitions.hex_0b.hex_26.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_RankEq
import Definitions.hex_73.hex_92.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_SectionIdentities

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau

def Statement : Prop :=
  Arithmetic.Parshin.SchemeSetting.ComputableBounds ∧
  Arithmetic.Parshin.SchemeSetting.SectionIdentities ∧
  Arithmetic.Parshin.SchemeSetting.DegreeIdentities ∧
  Arithmetic.Parshin.SchemeSetting.NodeIdentities ∧
  Arithmetic.Parshin.SchemeSetting.RankEq ∧
  Arithmetic.Parshin.SchemeSetting.FibreIdentities ∧
  Arithmetic.Parshin.SchemeSetting.GlobalModel



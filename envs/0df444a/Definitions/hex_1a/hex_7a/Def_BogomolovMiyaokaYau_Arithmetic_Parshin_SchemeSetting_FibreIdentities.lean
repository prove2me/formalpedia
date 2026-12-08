-- Prove2me | Definitions.hex_1a.hex_7a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_FibreIdentities
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_FibreIdentities
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:08.752683+00:00
-- url     : https://prove2.me/theorems/1a7aa075-59a7-5a2a-944e-361835900638
-- title:
--   Identities for fibres of models
-- statement:
--   Characterises models over Dedekind domains as proper flat schemes with the right generic fibre whose geometric fibres are smooth or nodal at each point.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:274

import Mathlib
import Definitions.hex_72.hex_bb.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsModel
import Definitions.hex_f8.hex_46.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsNode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing

def FibreIdentities : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsModel C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (Limits.pullback.snd f o) y 0



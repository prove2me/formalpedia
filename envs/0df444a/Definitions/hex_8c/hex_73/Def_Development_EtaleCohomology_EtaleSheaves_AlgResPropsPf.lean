-- Prove2me | Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
-- name    : Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:16.610048+00:00
-- url     : https://prove2.me/theorems/8c733434-8166-5d34-b9ae-779b07a000df
-- title:
--   Alg Res Props Pf
-- statement:
--   Definitions and structural lemmas for Alg Res Props Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgResPropsPf.lean

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
namespace LateralTheory.E.AlgResPropsPf
open LateralTheory.E.t_E3Cut
def Comp : Prop :=
  ∀ {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C), AlgRes f → AlgRes g → AlgRes (f ≫ g)
def Push : Prop :=
  ∀ {A B C D : CommRingCat.{0}} (f : A ⟶ B) (g : A ⟶ C) (u : B ⟶ D) (v : C ⟶ D), IsPushout f g u v → AlgRes f → AlgRes v
def EtAlg : Prop := ∀ {A B : CommRingCat.{0}} (f : A ⟶ B), Et f → AlgRes f
end LateralTheory.E.AlgResPropsPf



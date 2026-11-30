-- Prove2me | Definitions.hex_8a.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwAllF
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_TwAllF
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:05.161056+00:00
-- url     : https://prove2.me/theorems/8aada50d-f791-5692-9478-a6cf8d6586ea
-- title:
--   Tw All F
-- statement:
--   Definitions and structural lemmas for Tw All F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwAllF.lean

import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_e4.hex_bd.Def_Formalism_SharpRestriction_SmoothDesignExistence_EvSplit
import Definitions.hex_20.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwQDist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped ENNReal
namespace Formalism.MainNotions
open Formalism.MainNotions.N.TwAll
def GoodTwFAll {eps : ℝ} (Fm : FamP eps) : Prop :=
  Formalism.MainNotions.Pk.EvL Fm fun x hx i => ∃ I : TwIn (Fm.D x i), I.E = twE Fm x hx i ∧
            ∃ (Q : (Fm.D x i).what₂.places.Pl → Finset (PlE (Fm.D x i).host)) (k' : (Fm.D x i).what₂.places.Pl → ℕ)
              (psi' : ∀ w, (Fm.D x i).ntw.RCG ((Fm.ex x hx i).nch.twI w) (Q w) →*
                ((Fm.D x i).ntw.Ok ((Fm.ex x hx i).nch.twI w) (k' w))ˣ),
              ∀ w, (Fm.D x i).what₂.muAt w ≠ (Fm.D x i).what₂.mu0 → I.Ok ((Fm.ex x hx i).nch.twI w) ∧
                TwGoodAll (Fm.D x i) I ((Fm.ex x hx i).nch.twI w) ((Fm.ex x hx i).nch.sd w) (Q w) (k' w) (psi' w)
def TwGoodAtAll (D : D7) (C : NChoice D) (I : TwIn D) : Prop :=
  ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → I.Ok (C.twI w) ∧ TwGoodAll D I (C.twI w) (C.sd w) (C.Q w) (C.k' w) (C.psi' w)
def QDistinctF {eps : ℝ} (Fm : FamP eps) : Prop :=
  Formalism.MainNotions.Pk.EvL Fm fun x hx i => QDistinctAt (Fm.D x i) (Fm.ex x hx i).nch
end Formalism.MainNotions



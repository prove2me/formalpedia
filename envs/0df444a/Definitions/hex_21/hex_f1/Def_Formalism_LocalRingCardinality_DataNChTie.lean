-- Prove2me | Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
-- name    : Formalism_LocalRingCardinality_DataNChTie
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:42:59.575364+00:00
-- url     : https://prove2.me/theorems/21f18371-56ed-5197-90bc-ed5ed129b87d
-- title:
--   Data NCh Tie
-- statement:
--   Definitions and structural lemmas for Data NCh Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataNChTie.lean

import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option synthInstance.maxHeartbeats 400000 in

structure NChTie (D : D7) (c : NChoice D) : Prop where

  twOf_eq : ∀ a : D.nd.Loc, D.ntw.twOf a = c.twI (D.nd.w a)

  twSide_eq : ∀ a : D.nd.Loc, D.ntw.twSide a = c.sd (D.nd.w a)

  Q_eq : ∀ a : D.nd.Loc, D.nd.Q a = c.Q (D.nd.w a)

  psi_eq : ∃ ψ0 : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ),
    (∀ w, ψ0 (D.what₂.places.conj w) = ψ0 w) ∧
    (∀ w g, c.embW w ((ψ0 w g : (D.what₂.LL)ˣ) : D.what₂.LL) =
      algebraMap (c.Oe w) (FractionRing (c.Oe w)) (algebraMap (D.ntw.Ok (c.twI w) (c.k' w)) (c.Oe w)
        ((c.psi' w (D.ntw.art (c.twI w) (c.Q w) g) : (D.ntw.Ok (c.twI w) (c.k' w))ˣ) : D.ntw.Ok (c.twI w) (c.k' w)))) ∧
    (∀ (a : D.nd.Loc) g, D.nd.embK a ((ψ0 (D.nd.w a) g : (D.what₂.LL)ˣ) : D.what₂.LL) =
      algebraMap (D.nd.O a) (FractionRing (D.nd.O a)) ((D.ntw.psiL a g : (D.nd.O a)ˣ) : D.nd.O a))

  embedding_baseField_condition : ∀ w (x : D.LL0) (y z : D.ntw.O0 (c.twI w)), z ≠ 0 →
    (if c.sd w then D.ntw.emb0 (c.twI w) else D.ntw.emb0b (c.twI w)) x *
        algebraMap (D.ntw.O0 (c.twI w)) (FractionRing (D.ntw.O0 (c.twI w))) z =
      algebraMap (D.ntw.O0 (c.twI w)) (FractionRing (D.ntw.O0 (c.twI w))) y →
    c.embW w (x : D.what₂.LL) *
        algebraMap (c.Oe w) (FractionRing (c.Oe w)) (algebraMap (D.ntw.Ok (c.twI w) (c.k' w)) (c.Oe w)
          (algebraMap (D.ntw.O (c.twI w)) (D.ntw.Ok (c.twI w) (c.k' w)) (algebraMap (D.ntw.O0 (c.twI w)) (D.ntw.O (c.twI w)) z))) =
      algebraMap (c.Oe w) (FractionRing (c.Oe w)) (algebraMap (D.ntw.Ok (c.twI w) (c.k' w)) (c.Oe w)
        (algebraMap (D.ntw.O (c.twI w)) (D.ntw.Ok (c.twI w) (c.k' w)) (algebraMap (D.ntw.O0 (c.twI w)) (D.ntw.O (c.twI w)) y)))
structure ThData (D : D7) where
  xd0 : ∀ i j b, Set (D.nexp.Dat i j b)
  thetaBase_invariant_action : ∀ i j b, ∀ a ∈ xd0 i j b, ∀ u : D.nexp.U, D.nexp.actG i j b u (D.nexp.th i j b a) =
    ((D.nexp.psiU i b u : (FractionRing (D.ntw.O i))ˣ) : FractionRing (D.ntw.O i)) • D.nexp.th i j b a
end Formalism.BasicNotions
end



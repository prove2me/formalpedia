-- Prove2me | Definitions.hex_d5.hex_aa.Def_NCTBatch243
-- name    : NCTBatch243
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:00:09.530559+00:00
-- url     : https://prove2.me/theorems/d5aad590-6bac-54e6-afb8-caac054ce727
-- title:
--   The honest strategy and its auxiliary constraints
-- statement:
--   The explicit strategy assigns the original measurements and the additional register measurements to the corresponding questions. These assignments realize the auxiliary constraints of the introspection verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/Intro/HonestBits.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.Intro.HonestChain, MIPRE.Background.Tailored.Intro.LpIntroAux, MIPRE.Background.Tailored.Intro.Sound.

import Definitions.hex_be.hex_9f.Def_NCTBatch240
import Definitions.hex_f3.hex_67.Def_NCTBatch239
import Definitions.hex_0a.hex_d6.Def_NCTBatch136
import Definitions.hex_48.hex_27.Def_NCTBatch212
import Definitions.hex_27.hex_07.Def_NCTBatch215
import Definitions.hex_82.hex_0a.Def_NCTBatch199
import Definitions.hex_cf.hex_77.Def_NCTBatch232

/- MIPRE.Background.Tailored.Intro.HonestChain -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The honest strategy of the introspection verifier, explicitly

The completeness of the introspection compiler `MIPRE.Introspection.seven`
(`CanonicalComplete.output_hasPerfectPCC`) is proved through a chain of existential statements:
the input's strategy is carried to the padded source game (`VerifierSource.padded_hasPerfectPCC`),
the honest binary strategy is built on it and carried back to the canonical coordinates
(`NumberedComplete.exists_perfectPCC_with_format`), its answers are encoded
(`CanonicalComplete.exists_raw_perfectPCC`), and the typed strategy is detyped
(`DeciderProgram.exists_ambientPerfectPCC`). Phase 3c of `planning/aldous-lyons-track.md` needs
the measurement at each question as an explicit formula, so this file restates the chain as
definitions, each the construction the existential statement wraps, with its PCC property and
its value:

* `source`, `padded`: the input's strategy on the source game and on the padded source game;
* `canonical`: the honest strategy of the guarded game at the canonical parameters;
* `raw`: its answers encoded, a strategy of the typed game `rawGame`;
* `honest`: the detyped strategy, of the game `H` whose predicate is `Detyping.accepts` of
  `rawPredicate`.

The input is any perfect PCC strategy of the input verifier's game at index `2^n`.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.HonestChain

open Cost MIPRE.CL MIPRE.Introspection MIPRE.Introspection.CanonicalGame
open MIPRE.Introspection.DecisionCompiler MIPRE.Introspection.SourceCompiler
open MIPRE.Introspection.PauliSamplerParameters

local instance power_neZero (c lam n : ℕ) : NeZero (registerPower c lam n) :=
  ⟨by have := registerPower_pos c lam n; omega⟩

variable {c : ℕ} (W : Verifier 7) {lam n : ℕ}
  (RW : SyncStrategy (W.game (2 ^ n) ((2 ^ n) ^ lam)).doubled)

/-- The register bound of the input. -/
theorem dim_le (c : ℕ) (hc : 2 ≤ c) (hW : W.IsBounded lam) (hn : 1 ≤ n) :
    W.sampler.dim (2 ^ n) ≤ registerBits c lam n :=
  VerifierSource.dimension_le_registerBits hc W hW hn

/-! ## The input on the source games -/

/-- The input's strategy, on the source game (the same game, presented by its CL family). -/
def source : SyncStrategy (Honest.sourceGame (SourcePadding.Program.sourceFamily W n)
    (VerifierSource.predicate W n ((2 ^ n) ^ lam))).doubled :=
  RW.copy _

theorem source_isPCC (hRW : RW.IsPCC) : (source W RW).IsPCC :=
  SyncStrategy.isPCC_copy hRW _ fun x y => by rw [VerifierSource.sourceGame_eq]

theorem source_value (hv : RW.value = 1) : (source W RW).value = 1 := by
  refine (RW.value_copy _ (fun x y => by rw [VerifierSource.sourceGame_eq])
    (fun x y a b => by rw [VerifierSource.sourceGame_eq])).trans hv

/-- The input's strategy on the padded source game, measuring at the unpadded question. -/
def padded (hs : W.sampler.dim (2 ^ n) ≤ registerBits c lam n) :
    SyncStrategy (Honest.sourceGame (AuxiliaryDecision.padded W hs)
      (VerifierSource.paddedPredicate W hs ((2 ^ n) ^ lam))).doubled :=
  (SourcePadding.strategy (AuxiliaryProgram.firstEmbedding hs)
    (SourcePadding.Program.sourceFamily W n)
    (VerifierSource.predicate W n ((2 ^ n) ^ lam)) (source W RW)).copy _

theorem padded_game_eq (hs : W.sampler.dim (2 ^ n) ≤ registerBits c lam n) :
    Honest.sourceGame (AuxiliaryDecision.padded W hs)
      (VerifierSource.paddedPredicate W hs ((2 ^ n) ^ lam)) =
    Honest.sourceGame (SourcePadding.family (AuxiliaryProgram.firstEmbedding hs)
        (SourcePadding.Program.sourceFamily W n))
      (SourcePadding.decider (AuxiliaryProgram.firstEmbedding hs)
        (VerifierSource.predicate W n ((2 ^ n) ^ lam))) :=
  SourcePadding.sourceGame_depthFamily (AuxiliaryProgram.firstEmbedding hs)
    (SourcePadding.Program.sourceFamily W n)
    (VerifierSource.predicate W n ((2 ^ n) ^ lam)) (by decide)
    (fun w => (W.sampler.cl_exactlyOn _ _).supportedOn)

theorem padded_isPCC (hs : W.sampler.dim (2 ^ n) ≤ registerBits c lam n) (hRW : RW.IsPCC) :
    (padded W RW hs).IsPCC :=
  SyncStrategy.isPCC_copy (SourcePadding.strategy_isPCC _ _ _ _ (source_isPCC W RW hRW))
    _ fun x y => by rw [padded_game_eq]

theorem padded_value (hs : W.sampler.dim (2 ^ n) ≤ registerBits c lam n) (hRW : RW.IsPCC)
    (hv : RW.value = 1) : (padded W RW hs).value = 1 :=
  ((SourcePadding.strategy _ _ _ _).value_copy _ (fun x y => by rw [padded_game_eq])
    (fun x y a b => by rw [padded_game_eq])).trans
    (SourcePadding.strategy_value _ _ _ _ (source_isPCC W RW hRW)
      (source_value W RW hv))

/-! ## The honest strategy of the guarded game -/

section Canonical

variable (hc1 : 1 ≤ c) (he : Even c) (hs : W.sampler.dim (2 ^ n) ≤ registerBits c lam n)

/-- The source family in the binary Weyl coordinates. -/
abbrev family : Bool → CLFun 𝔽₂ (BinaryComplete.Coord (registerPower c lam n) (fieldBits c lam n))
    7 :=
  SourceReindex.family (numbering c lam n) (AuxiliaryDecision.padded W hs)

/-- The source predicate in the binary Weyl coordinates. -/
abbrev decider := SourceReindex.decider (numbering c lam n)
  (VerifierSource.paddedPredicate W hs ((2 ^ n) ^ lam))

/-- The input's strategy in the binary Weyl coordinates. -/
abbrev reindexed := SourceReindex.strategy (numbering c lam n) (AuxiliaryDecision.padded W hs)
  (VerifierSource.paddedPredicate W hs ((2 ^ n) ^ lam)) (padded W RW hs)

theorem family_supported (w : Bool) : (family W hs w).SupportedOn Finset.univ := by
  exact ((AuxiliaryDecision.padded_supported W hs w).reindex (numbering c lam n)).mono
    (Finset.subset_univ _)

/-- **The honest binary strategy** (`BinaryComplete.strategy`), at the canonical parameters. -/
abbrev binary :=
  BinaryComplete.strategy (d := 1) (family W hs) (decider W hs) (reindexed W RW hs)
    (divides c hc1 lam n) (basis c he lam n) (family_supported W hs)

/-- The honest strategy of the quotient game in the binary Weyl coordinates. -/
abbrev quotient :=
  (BinaryComplete.quotientHonest (d := 1) (family W hs) (decider W hs) (reindexed W RW hs)
    (divides c hc1 lam n) (basis c he lam n) (family_supported W hs)
    (selector c hc1 lam n) (permutation c lam n)).copy
    (AuxiliaryQuotient.reindexedGame (numbering c lam n) QLD.adj (.pauli .X) (.pauli .Z)
      (QLD.PauliCL.ExplicitSeed.binaryPresentation (selector c hc1 lam n) (basis c he lam n))
      (AuxiliaryDecision.padded W hs) (NumberedComplete.project (d := 1) (numbering c lam n)
        (basis c he lam n))
      (VerifierSource.paddedPredicate W hs ((2 ^ n) ^ lam))
      (ExplicitGame.pauliCheck (divides c hc1 lam n) (permutation c lam n)
        (basis c he lam n))).doubled

/-- **The honest strategy of the guarded game**, the strategy of
`CanonicalGame.exists_perfectPCC`. -/
def canonical : SyncStrategy (guarded c hc1 he lam n W hs).doubled :=
  (AuxiliaryQuotient.originalPCC (numbering c lam n) QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.ExplicitSeed.binaryPresentation (selector c hc1 lam n) (basis c he lam n))
    (AuxiliaryDecision.padded W hs)
    (NumberedComplete.project (d := 1) (numbering c lam n) (basis c he lam n))
    (VerifierSource.paddedPredicate W hs ((2 ^ n) ^ lam))
    (ExplicitGame.pauliCheck (divides c hc1 lam n) (permutation c lam n) (basis c he lam n))
    (quotient W RW hc1 he hs)).copy _

theorem quotient_game_eq :
    AuxiliaryQuotient.reindexedGame (numbering c lam n) QLD.adj (.pauli .X) (.pauli .Z)
      (QLD.PauliCL.ExplicitSeed.binaryPresentation (selector c hc1 lam n) (basis c he lam n))
      (AuxiliaryDecision.padded W hs) (NumberedComplete.project (d := 1) (numbering c lam n)
        (basis c he lam n))
      (VerifierSource.paddedPredicate W hs ((2 ^ n) ^ lam))
      (ExplicitGame.pauliCheck (divides c hc1 lam n) (permutation c lam n)
        (basis c he lam n)) =
    BinaryComplete.explicitQuotientGame (d := 1) (family W hs) (decider W hs)
      (divides c hc1 lam n) (basis c he lam n) (selector c hc1 lam n) (permutation c lam n) := by
  have hproj : (fun a : QLD.Answer (field c lam n).carrier (registerPower c lam n) 1 =>
      reindexEquiv (numbering c lam n) (NumberedComplete.project (numbering c lam n)
        (basis c he lam n) a)) = BinaryComplete.project (basis c he lam n) := by
    funext a
    exact (reindexEquiv (numbering c lam n)).apply_symm_apply _
  change AuxiliaryQuotient.game _ _ _ _ _ _ _ _ = _
  rw [hproj]
  rfl

theorem quotient_isPCC (hRW : RW.IsPCC) : (quotient W RW hc1 he hs).IsPCC :=
  SyncStrategy.isPCC_copy
    (BinaryComplete.quotientHonest_isPCC _ _ _ _ _ _ _ _
      (SAT.shoupSelfDualNormalBasis_selfDual _ _ _) (selector_eq c hc1 lam n)
      (SourceReindex.strategy_isPCC _ _ _ _ (padded_isPCC W RW hs hRW))) _
    fun x y => by rw [quotient_game_eq]; rfl

theorem quotient_value (hRW : RW.IsPCC) (hv : RW.value = 1) :
    (quotient W RW hc1 he hs).value = 1 :=
  (SyncStrategy.value_copy _ _ (fun x y => by rw [quotient_game_eq]; rfl)
    (fun x y a b => by rw [quotient_game_eq]; rfl)).trans
    (BinaryComplete.quotientHonest_value _ _ _ _ _ _ _ _
      (SAT.shoupSelfDualNormalBasis_selfDual _ _ _) (selector_eq c hc1 lam n) le_rfl
      (SourceReindex.strategy_isPCC _ _ _ _ (padded_isPCC W RW hs hRW))
      ((SourceReindex.strategy_value _ _ _ _).trans (padded_value W RW hs hRW hv)))

theorem canonical_prefixGuard (q : Bool × CL.Detyping.Question DecisionKernel.Label
      (Fin (PauliSampler.dimension c lam n)))
    (a : CanonicalComplete.Answer c lam n) (ha : (canonical W RW hc1 he hs).P.M q a ≠ 0) :
    PrefixGuard.holds (AuxiliaryDecision.padded W hs) q.2.1 a :=
  AuxiliaryQuotient.originalPCC_prefixGuard (numbering c lam n) QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.ExplicitSeed.binaryPresentation (selector c hc1 lam n) (basis c he lam n))
    (AuxiliaryDecision.padded W hs)
    (NumberedComplete.project (d := 1) (numbering c lam n) (basis c he lam n))
    (VerifierSource.paddedPredicate W hs ((2 ^ n) ^ lam))
    (ExplicitGame.pauliCheck (divides c hc1 lam n) (permutation c lam n) (basis c he lam n))
    (quotient W RW hc1 he hs)
    (fun q a ha => BinaryComplete.quotientHonest_prefixGuard (family W hs) (decider W hs)
      (reindexed W RW hs) (divides c hc1 lam n) (basis c he lam n) (family_supported W hs)
      (selector c hc1 lam n) (permutation c lam n) q a ha) q a ha

theorem canonical_isPCC (hRW : RW.IsPCC) : (canonical W RW hc1 he hs).IsPCC :=
  PrefixGuard.copied_isPCC _ _ _ _
    (AuxiliaryQuotient.originalPCC_isPCC _ _ _ _ _ _ _ _ _ _ (quotient_isPCC W RW hc1 he hs hRW))

theorem canonical_value (hRW : RW.IsPCC) (hv : RW.value = 1) :
    (canonical W RW hc1 he hs).value = 1 :=
  PrefixGuard.copied_value_eq_one _ _ _ _ (canonical_prefixGuard W RW hc1 he hs)
    ((AuxiliaryQuotient.originalPCC_value _ _ _ _ _ _ _ _ _ _).trans
      (quotient_value W RW hc1 he hs hRW hv))

theorem quotient_introspect (side w : Bool) (payload : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n))
    (a : Verifier.Answers ((2 ^ n) ^ lam))
    (ha : (quotient W RW hc1 he hs).P.M (side, .inr (.introspect, w), payload) (.pair y a) ≠ 0) :
    ∃ x, (family W hs w).eval x = y :=
  BinaryComplete.quotientHonest_introspect (d := 1) (family W hs) (decider W hs)
    (reindexed W RW hs) (divides c hc1 lam n) (basis c he lam n) (family_supported W hs)
    (selector c hc1 lam n) (permutation c lam n) side w payload _ a ha

set_option backward.isDefEq.respectTransparency false in
theorem canonical_introspect (side w : Bool) (payload : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (y : Fin (registerBits c lam n) → 𝔽₂) (a : Verifier.Answers ((2 ^ n) ^ lam))
    (ha : (canonical W RW hc1 he hs).P.M (side, .inr (.introspect, w), payload)
      (.pair y a) ≠ 0) :
    ∃ x, (AuxiliaryDecision.padded W hs w).eval x = y := by
  have ha' : (quotient W RW hc1 he hs).P.M (side, .inr (.introspect, w), payload)
      (.pair (reindexEquiv (numbering c lam n) y) a) ≠ 0 := ha
  obtain ⟨x, hx⟩ := quotient_introspect W RW hc1 he hs side w payload _ a ha'
  refine ⟨(reindexEquiv (numbering c lam n)).symm x, ?_⟩
  change ((AuxiliaryDecision.padded W hs w).reindex (numbering c lam n)).eval x =
    reindexEquiv (numbering c lam n) y at hx
  rw [CLFun.eval_reindex'] at hx
  exact (reindexEquiv (numbering c lam n)).injective hx

theorem quotient_pauli_format (side : Bool) (t : QLD.Ty)
    (payload : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (a : QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
    (ha : (quotient W RW hc1 he hs).P.M (side, .inl t, payload) (.pauli a) ≠ 0) :
    (QLD.PauliCL.ExplicitSeed.binaryDecode (permutation c lam n) (basis c he lam n) t
      payload).fmtOk a = true :=
  BinaryComplete.quotientHonest_pauli_format (d := 1) (family W hs) (decider W hs)
    (reindexed W RW hs) (divides c hc1 lam n) (basis c he lam n) (family_supported W hs)
    (selector c hc1 lam n) (permutation c lam n) side t payload a ha

theorem canonical_pauli_format (side : Bool) (t : QLD.Ty)
    (payload : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (a : QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
    (ha : (canonical W RW hc1 he hs).P.M (side, .inl t, payload) (.pauli a) ≠ 0) :
    (QLD.PauliCL.ExplicitSeed.binaryDecode (permutation c lam n) (basis c he lam n) t
      payload).fmtOk a = true := by
  have ha' : (quotient W RW hc1 he hs).P.M (side, .inl t, payload) (.pauli a) ≠ 0 := ha
  exact quotient_pauli_format W RW hc1 he hs side t payload a ha'

end Canonical

/-! ## The encoded and detyped strategies -/

section Raw

variable (hc : 2 ≤ c) (he : Even c) (U : ClockedUniversalMachine) (hW : W.IsBounded lam)
  (hn : 1 ≤ n)

theorem one_le_c (hc : 2 ≤ c) : 1 ≤ c := by omega

/-- **The honest strategy of the typed game**: the honest strategy of the guarded game, its
answers encoded as bit strings (`CanonicalComplete.encodeAnswer`). -/
def raw :
    SyncStrategy (rawGame c (one_le_c hc) he U (W.sampler.prog, W.decider.prog) lam n).doubled :=
  (canonical W RW (one_le_c hc) he (dim_le W c hc hW hn)).mergeAnswersByQuestion
    (rawGame c (one_le_c hc) he U (W.sampler.prog, W.decider.prog) lam n).doubled
    fun _ a => CanonicalComplete.encodeAnswer c hc lam n a

theorem raw_isPCC (hRW : RW.IsPCC) : (raw W RW hc he U hW hn).IsPCC :=
  SyncStrategy.isPCC_mergeAnswersByQuestion _ _ _ (fun _ _ => rfl)
    (canonical_isPCC W RW _ he _ hRW)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
theorem raw_value (hRW : RW.IsPCC) (hv : RW.value = 1) : (raw W RW hc he U hW hn).value = 1 := by
  have hc1 := one_le_c hc
  have hs := dim_le W c hc hW hn
  unfold raw
  refine SyncStrategy.perfect_mergeAnswersByQuestion
    (canonical W RW (one_le_c hc) he (dim_le W c hc hW hn))
    (rawGame c (one_le_c hc) he U (W.sampler.prog, W.decider.prog) lam n).doubled
    (fun _ a => CanonicalComplete.encodeAnswer c hc lam n a) (fun _ _ => rfl) ?_
    (canonical_value W RW _ he _ hRW hv)
  intro q r a b _ ha hb hd
  have hfa := CanonicalComplete.pauliFormatted_of_support c hc1 he lam n W hs _
    (canonical_pauli_format W RW hc1 he hs) q a ha
  have hfb := CanonicalComplete.pauliFormatted_of_support c hc1 he lam n W hs _
    (canonical_pauli_format W RW hc1 he hs) r b hb
  have hsa := CanonicalComplete.sourceOutput_of_support c hc1 he lam n W hs _
    (canonical_introspect W RW hc1 he hs) q a ha
  have hsb := CanonicalComplete.sourceOutput_of_support c hc1 he lam n W hs _
    (canonical_introspect W RW hc1 he hs) r b hb
  rw [Game.doubled_D] at hd ⊢
  split_ifs at hd ⊢ with hside
  · have hacc := (PrefixGuard.game_accepts_iff (AuxiliaryDecision.padded W hs)
      Prod.fst (CanonicalGame.quotient c hc1 he lam n W hs) q.2 r.2 a b).mp hd
    exact CanonicalComplete.encoded_accepts c hc he U W hW hn hs q.2 r.2 a b hfa hfb
      hacc.1 hacc.2.1 hsa hsb hacc.2.2

/-- The constant answer off the decodable views. -/
def answer₀ : Verifier.Answers (outerBound c lam n) := ⟨[], by simp⟩

/-- **The honest strategy of the detyped game** `H` of the introspection verifier
(`Detyping.complete` of `raw`, the constant answer `[]` off the decodable views). -/
def honest : SyncStrategy (Detyping.game graph
    (CL.Detyping.DeciderProgram.sourceFamily (extendedSampler c (one_le_c hc) he lam) n)
    (rawPredicate c (one_le_c hc) he U (W.sampler.prog, W.decider.prog) lam n)).doubled :=
  Detyping.complete graph (TypeGraph.edges_nonempty QLD.adj (.pauli .X) (.pauli .Z) 7)
    (CL.Detyping.DeciderProgram.sourceFamily (extendedSampler c (one_le_c hc) he lam) n)
    (rawPredicate c (one_le_c hc) he U (W.sampler.prog, W.decider.prog) lam n)
    (raw W RW hc he U hW hn) answer₀

theorem honest_isPCC (hRW : RW.IsPCC) : (honest W RW hc he U hW hn).IsPCC :=
  Detyping.complete_isPCC _ (TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z)) _ _
    (fun w t => (extendedSampler c (one_le_c hc) he lam).cl_exactlyOn n (Player.ofBool w) t)
    (by decide) _ _ (raw_isPCC W RW hc he U hW hn hRW) _

theorem honest_value (hRW : RW.IsPCC) (hv : RW.value = 1) :
    (honest W RW hc he U hW hn).value = 1 :=
  Detyping.complete_value _ (TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z)) _ _
    (fun w t => (extendedSampler c (one_le_c hc) he lam).cl_exactlyOn n (Player.ofBool w) t)
    (by decide) _ _ (raw_value W RW hc he U hW hn hRW hv) _

end Raw

end MIPRE.Tailored.Intro.HonestChain

end
end

/- MIPRE.Background.Tailored.Intro.LpIntroAux -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The auxiliary constraints of the introspection processor

Issue #281. At a pair of auxiliary labels `t, u` (fixed: the processor branches on the edge
over the finite label alphabet) and two readable answers `aR, bR`, the constraints
`AuxCons.auxPair` of `Typed.consRaw` as a `Cost.PolyTimeFun` on the environment and the two
answers (`DIn`): the readable conditions at both registers (`GP`), the consistency list
(`sameP`), and the directed lists of both orientations (`dirP`), assembled by `auxPairF`.

The data of each clause are read off the kernel's context (`CLData`) and the clocked runs of the
input's programs (`InputRuns`); the stage data are correct under the prefix guards, which the
readable conditions contain, so `dirP_spec` assumes them and `auxPairP_spec` does not.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.LpIntro

open Cost Cost.Data Cost.PolyTimeFun CL MIPRE.Introspection InputRuns

/-! ## Two answers in the environment -/

/-- The environment and two readable answers. -/
abbrev DIn := Env × BitStr × BitStr

def dE : PolyTimeFun DIn Env := fst
def dA : PolyTimeFun DIn BitStr := fst.comp snd
def dB : PolyTimeFun DIn BitStr := snd.comp snd

@[simp] theorem dE_apply (d : DIn) : dE d = d.1 := rfl
@[simp] theorem dA_apply (d : DIn) : dA d = d.2.1 := rfl
@[simp] theorem dB_apply (d : DIn) : dB d = d.2.2 := rfl

/-- The answers swapped. -/
def swapD : PolyTimeFun DIn DIn := dE.pair (dB.pair dA)

@[simp] theorem swapD_apply (e : Env) (a b : BitStr) : swapD (e, a, b) = (e, b, a) := rfl

/-- The window `win a o m`, `o` and `m` in unary. -/
def winF (a : PolyTimeFun DIn BitStr) (o m : PolyTimeFun DIn Unary) : PolyTimeFun DIn BitStr :=
  takeOf (dropOf a o) m

@[simp] theorem winF_apply (a : PolyTimeFun DIn BitStr) (o m : PolyTimeFun DIn Unary) (d : DIn) :
    winF a o m d = win (a d) (o d).length (m d).length := rfl

/-- The register `win a 0 Q` of an answer. -/
def regOf (a : PolyTimeFun DIn BitStr) : PolyTimeFun DIn BitStr := takeOf a (eQ.comp dE)

@[simp] theorem regOf_apply (a : PolyTimeFun DIn BitStr) (d : DIn) :
    regOf a d = win (a d) 0 d.1.2.2.2.2.1.length := by
  simp [regOf, win]

/-- The two registers. -/
abbrev ya : PolyTimeFun DIn BitStr := regOf dA
abbrev yb : PolyTimeFun DIn BitStr := regOf dB

/-- A register-level program at a computed register. -/
def atReg {X : Type} [SizedEncoding X] (F : PolyTimeFun RIn X) (y : PolyTimeFun DIn BitStr) :
    PolyTimeFun DIn X :=
  F.comp (dE.pair y)

@[simp] theorem atReg_apply {X : Type} [SizedEncoding X] (F : PolyTimeFun RIn X)
    (y : PolyTimeFun DIn BitStr) (d : DIn) : atReg F y d = F (d.1, y d) := rfl

/-- A kernel datum of role `w` at a computed register. -/
def kAt {X : Type} [SizedEncoding X] (F : PolyTimeFun CLData.Input X) (w : Bool)
    (y : PolyTimeFun DIn BitStr) : PolyTimeFun DIn X :=
  F.comp (((ctxP w).comp dE).pair y)

@[simp] theorem kAt_apply {X : Type} [SizedEncoding X] (F : PolyTimeFun CLData.Input X) (w : Bool)
    (y : PolyTimeFun DIn BitStr) (d : DIn) : kAt F w y d = F (ctxP w d.1, y d) := rfl

/-- `(Q, R)`. -/
def qr : PolyTimeFun DIn (Unary × Unary) := (eQ.comp dE).pair (eR.comp dE)

@[simp] theorem qr_apply (d : DIn) : qr d = (d.1.2.2.2.2.1, d.1.2.2.2.2.2) := rfl

/-- Equality of two computed bit strings. -/
def eqB (a b : PolyTimeFun DIn BitStr) : PolyTimeFun DIn Bool := ap₂ SAT.ArrayProg.eqBits a b

@[simp] theorem eqB_apply (a b : PolyTimeFun DIn BitStr) (d : DIn) :
    eqB a b d = decide (a d = b d) := rfl

/-! ## The clauses -/

variable (U : ClockedUniversalMachine)

/-- The input-answer equality between label `t` at `aR` and label `u` at `bR`: equal splits and
equal readable input answers. -/
def srcEqB (t u : AuxType 7 × Bool) : PolyTimeFun DIn Bool :=
  andOf (eqUOf (atReg (splitU U false t) ya) (atReg (splitU U false u) yb))
    (andOf (eqUOf (atReg (splitU U true t) ya) (atReg (splitU U true u) yb))
      (eqB (winF dA (eQ.comp dE) (atReg (splitU U false t) ya))
        (winF dB (eQ.comp dE) (atReg (splitU U false u) yb))))

/-- Consistency at the label `t`: `sameCons`. -/
def sameP (t : AuxType 7 × Bool) : PolyTimeFun DIn (List BitStr) :=
  sameConsF.comp (qr.pair ((const (isHideT t.1, isReadT t.1)).pair
    (((eqB ya yb).pair (srcEqB U t t)).pair (atReg (splitU U true t) ya))))

/-- The sampling comparison: `sampleCons`. -/
def sampleP (w : Bool) : PolyTimeFun DIn (List BitStr) :=
  sampleConsF.comp (qr.pair (((eqB ya (kAt (CLData.eval U) w yb)).pair
    (srcEqB U (.introspect, w) (.sample, w))).pair (atReg (splitU U true (.introspect, w)) ya)))

/-- The reading comparison: `readCons`. -/
def readP (w : Bool) : PolyTimeFun DIn (List BitStr) :=
  readConsF.comp (qr.pair (((eqB ya yb).pair
    (srcEqB U (.introspect, w) (.read, w))).pair (atReg (splitU U true (.introspect, w)) ya)))

/-- The last Hide against Read: `hideReadCons`. -/
def hideReadP (w : Bool) : PolyTimeFun DIn (List BitStr) :=
  hideReadConsF.comp (qr.pair (eqB (kAt (CLData.outputPrefix U 6) w ya)
    (kAt (CLData.outputPrefix U 6) w yb)))

/-- Consecutive Hide levels `k`, `k + 1`: `hideNextCons`. -/
def hideNextP (w : Bool) (k : ℕ) : PolyTimeFun DIn (List BitStr) :=
  hideNextConsF.comp ((eQ.comp dE).pair ((eqB (kAt (CLData.outputPrefix U k) w ya)
    (kAt (CLData.outputPrefix U k) w yb)).pair (((kAt (CLData.register U (k + 1)) w yb).pair
      ((kAt (CLData.register U (k + 2)) w yb).pair (kAt (CLData.factor U (k + 1)) w yb))).pair
        (kAt (CLData.kernelGenerators U (k + 1)) w yb))))

/-- The source game's constraints: the input's processor at the two Introspect registers. -/
def sourceP : PolyTimeFun DIn (List BitStr) :=
  let sRa := atReg (splitU U false (.introspect, false)) ya
  let sLa := atReg (splitU U true (.introspect, false)) ya
  let sRb := atReg (splitU U false (.introspect, true)) yb
  let sLb := atReg (splitU U true (.introspect, true)) yb
  let run := (lpRun U).comp ((eClock.comp dE).pair ((eM.comp dE).pair ((eIdx.comp dE).pair
    ((atReg (srcQP U (.introspect, false)) ya).pair ((atReg (srcQP U (.introspect, true)) yb).pair
      ((winF dA (eQ.comp dE) sRa).pair (winF dB (eQ.comp dE) sRb)))))))
  sourceConsF.comp (qr.pair (((sRa.pair sLa).pair (sRb.pair sLb)).pair run))

/-- One orientation of the directed auxiliary checks: `dirAux`. -/
def dirP : AuxType 7 × Bool → AuxType 7 × Bool → PolyTimeFun DIn (List BitStr)
  | (.introspect, w), (.sample, v) => if w = v then sampleP U w else const []
  | (.introspect, w), (.read, v) => if w = v then readP U w else const []
  | (.hide k, w), (.read, v) => if w = v ∧ k.val + 1 = 7 then hideReadP U w else const []
  | (.hide k, w), (.hide j, v) =>
      if w = v ∧ k.val + 1 = j.val then hideNextP U w k.val else const []
  | (.introspect, false), (.introspect, true) => sourceP U
  | _, _ => const []

/-- The length of a label's answers: `auxLen`. -/
def auxLenU (t : AuxType 7 × Bool) : PolyTimeFun DIn Unary :=
  auxLenF.comp (qr.pair (const (isHideT t.1, isReadT t.1)))

/-- **The constraints at a pair of auxiliary labels**: `auxPair`. -/
def auxPairP (t u : AuxType 7 × Bool) : PolyTimeFun DIn (List BitStr) :=
  auxPairF.comp (((andOf (atReg (GP U t) ya) (atReg (GP U u) yb)).pair
      (const (decide (t = u)))).pair
    (((auxLenU t).pair (auxLenU u)).pair ((sameP U t).pair ((dirP U t u).pair
      ((dirP U u t).comp swapD)))))

/-! ## Correctness -/

section Correct

variable {c lam n : ℕ} (T : TailoredVerifier 7) (V : Verifier 7) (hT : T.IsBounded lam)
  (hV : V.IsBounded lam) (hn : 1 ≤ n) (hsamp : V.sampler.prog = T.sampler.prog)
  (hs : V.sampler.dim (2 ^ n) ≤ QQ c lam n)

theorem envT_Q (c lam n : ℕ) (T : TailoredVerifier 7) :
    (envT c lam n T).2.2.2.2.1 = unary (QQ c lam n) := rfl

theorem envT_R (c lam n : ℕ) (T : TailoredVerifier 7) :
    (envT c lam n T).2.2.2.2.2 = unary ((2 ^ n) ^ lam) := by
  simp [envT, envOf, SourceCompiler.originalBound_eq]

theorem length_win_Q {a : BitStr} {Q : ℕ} (h : Q ≤ a.length) : (win a 0 Q).length = Q :=
  length_win (by omega)

include hT hV hn hsamp in
theorem srcEqB_envT (t u : AuxType 7 × Bool) (aR bR : BitStr) (ha : QQ c lam n ≤ aR.length)
    (hb : QQ c lam n ≤ bR.length) :
    srcEqB U t u (envT c lam n T, aR, bR) =
      decide (srcSplitR T V hs t (win aR 0 (QQ c lam n)) =
          srcSplitR T V hs u (win bR 0 (QQ c lam n)) ∧
        srcSplitL T V hs t (win aR 0 (QQ c lam n)) = srcSplitL T V hs u (win bR 0 (QQ c lam n)) ∧
        win aR (QQ c lam n) (srcSplitR T V hs t (win aR 0 (QQ c lam n))) =
          win bR (QQ c lam n) (srcSplitR T V hs u (win bR 0 (QQ c lam n)))) := by
  simp only [srcEqB, andOf_apply, eqUOf_apply, eqB_apply, winF_apply, atReg_apply, regOf_apply,
    dA_apply, dB_apply, comp_apply, dE_apply, eQ_apply, envT_Q, length_unary,
    splitU_envT U T V hT hV hn hsamp hs _ _ _ (length_win_Q ha),
    splitU_envT U T V hT hV hn hsamp hs _ _ _ (length_win_Q hb), Bool.decide_and]
  rfl

include hT hV hn hsamp in
/-- **Consistency at a label.** -/
theorem sameP_spec (t : AuxType 7 × Bool) (aR bR : BitStr) (ha : QQ c lam n ≤ aR.length)
    (hb : QQ c lam n ≤ bR.length) :
    sameP U t (envT c lam n T, aR, bR) =
      sameCons (QQ c lam n) ((2 ^ n) ^ lam) (srcSplitR T V hs) (srcSplitL T V hs) t aR bR := by
  rw [← sameConsF_spec]
  simp only [sameP, comp_apply, pair_apply, qr_apply, const_apply, eqB_apply, regOf_apply,
    dA_apply, dB_apply, atReg_apply, envT_Q, envT_R, length_unary,
    srcEqB_envT U T V hT hV hn hsamp hs t t aR bR ha hb,
    splitU_envT U T V hT hV hn hsamp hs _ _ _ (length_win_Q ha)]
  rfl

theorem toBits_inj {s : ℕ} {a b : Fin s → 𝔽₂} : CL.toBits a = CL.toBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg (CL.ofBits s) h, fun h => h ▸ rfl⟩

theorem decide_eq_toBits {Q : ℕ} {y : BitStr} (hy : y.length = Q) (X : Fin Q → 𝔽₂) :
    decide (y = CL.toBits X) = decide (CL.ofBits Q y = X) := by
  conv_lhs => rw [← toBits_ofBits hy]
  exact decide_eq_decide.2 toBits_inj

/-- The kernel generators of `regKerGens`, as bit strings, are the solver's output. -/
theorem regKerGens_toBits (Q : ℕ) (S : Finset (Fin Q)) (M : CL.RegLinear 𝔽₂ S) :
    (regKerGens Q S M).map CL.toBits = LowDegree.BinaryLinear.kernelGeneratorsProg
      (unary Q, LowDegree.BinaryLinear.matrixBits (LinearMap.toMatrix' M.toLinearMap)) := by
  rw [regKerGens, List.map_map]
  conv_rhs => rw [← List.map_id (LowDegree.BinaryLinear.kernelGeneratorsProg _)]
  apply List.map_congr_left
  intro v hv
  exact toBits_ofBits ((kernelGens_correct (LinearMap.toMatrix' M.toLinearMap)).1 v hv).1

/-- A `λ`-bounded tailored verifier's lengths are at most `m^λ`. -/
theorem lenOf_le {T : TailoredVerifier 7} {lam m : ℕ} (hT : T.IsBounded lam)
    (hm : 2 ≤ m) (x : BitStr) (κ : Bool) : T.lenOf m x κ ≤ m ^ lam := by
  unfold TailoredVerifier.lenOf
  split_ifs with h
  · exact (hT.1 m hm).2.2.2.2 x κ _ h.choose_spec
  · exact Nat.zero_le _

/-- The padded CL functions of the input. -/
abbrev LL (V : Verifier 7) {n Q : ℕ} (hs : V.sampler.dim (2 ^ n) ≤ Q) :
    Bool → CL.CLFun 𝔽₂ (Fin Q) 7 :=
  AuxiliaryDecision.padded V hs

include hT hsamp in
theorem kAt_envT {X : Type} [SizedEncoding X] (F : PolyTimeFun CLData.Input X) (w : Bool)
    (y : PolyTimeFun DIn BitStr) (aR bR : BitStr) :
    kAt F w y (envT c lam n T, aR, bR) =
      F (CLData.context V lam n (QQ c lam n) w, y (envT c lam n T, aR, bR)) := by
  rw [kAt_apply, ctxP_envT T V hT hsamp]

include hT hV hn hsamp in
/-- **The sampling comparison.** -/
theorem sampleP_spec (w : Bool) (aR bR : BitStr) (ha : QQ c lam n ≤ aR.length)
    (hb : QQ c lam n ≤ bR.length) :
    sampleP U w (envT c lam n T, aR, bR) =
      sampleCons (QQ c lam n) ((2 ^ n) ^ lam) (srcSplitR T V hs) (srcSplitL T V hs) (LL V hs) w
        aR bR := by
  rw [← sampleConsF_spec]
  have hyb := length_win_Q hb
  have he : CLData.eval U (CLData.context V lam n (QQ c lam n) w, win bR 0 (QQ c lam n)) =
      CL.toBits ((LL V hs w).eval (CL.ofBits (QQ c lam n) (win bR 0 (QQ c lam n)))) := by
    conv_lhs => rw [← toBits_ofBits hyb]
    exact CLData.eval_correct U V hV hn hs w _
  simp only [sampleP, comp_apply, pair_apply, qr_apply, eqB_apply, regOf_apply,
    dA_apply, dB_apply, atReg_apply, envT_Q, envT_R, length_unary,
    kAt_apply, ctxP_envT T V hT hsamp, he, decide_eq_toBits (length_win_Q ha), srcSplitL,
    srcEqB_envT U T V hT hV hn hsamp hs _ _ aR bR ha hb,
    splitU_envT U T V hT hV hn hsamp hs _ _ _ (length_win_Q ha)]

include hT hV hn hsamp in
/-- **The reading comparison.** -/
theorem readP_spec (w : Bool) (aR bR : BitStr) (ha : QQ c lam n ≤ aR.length)
    (hb : QQ c lam n ≤ bR.length) :
    readP U w (envT c lam n T, aR, bR) =
      readCons (QQ c lam n) ((2 ^ n) ^ lam) (srcSplitR T V hs) (srcSplitL T V hs) w aR bR := by
  rw [← readConsF_spec]
  simp only [readP, comp_apply, pair_apply, qr_apply, eqB_apply, regOf_apply, srcSplitL,
    dA_apply, dB_apply, atReg_apply, envT_Q, envT_R, length_unary,
    srcEqB_envT U T V hT hV hn hsamp hs _ _ aR bR ha hb,
    splitU_envT U T V hT hV hn hsamp hs _ _ _ (length_win_Q ha)]

include hV hn in
theorem outputPrefix_at (w : Bool) {k : ℕ} (hk : k ≤ 7) (y : BitStr)
    (hy : y.length = QQ c lam n)
    (hg : CLData.Guard V hs w (k - 1) (CL.ofBits (QQ c lam n) y)) :
    CLData.outputPrefix U k (CLData.context V lam n (QQ c lam n) w, y) =
      CL.toBits ((LL V hs w).outputPrefix k (CL.ofBits (QQ c lam n) y)) := by
  conv_lhs => rw [← toBits_ofBits hy]
  exact CLData.outputPrefix_correct U V hV hn hs w hk _ hg

include hT hV hn hsamp in
/-- **The last Hide against Read**, under the prefix guards at level `6`. -/
theorem hideReadP_spec (w : Bool) (aR bR : BitStr) (ha : QQ c lam n ≤ aR.length)
    (hb : QQ c lam n ≤ bR.length)
    (hga : CLData.Guard V hs w 6 (CL.ofBits (QQ c lam n) (win aR 0 (QQ c lam n))))
    (hgb : CLData.Guard V hs w 6 (CL.ofBits (QQ c lam n) (win bR 0 (QQ c lam n)))) :
    hideReadP U w (envT c lam n T, aR, bR) =
      hideReadCons (QQ c lam n) ((2 ^ n) ^ lam) (LL V hs) w aR bR := by
  rw [← hideReadConsF_spec]
  simp only [hideReadP, comp_apply, pair_apply, qr_apply, eqB_apply, regOf_apply,
    dA_apply, dB_apply, envT_Q, envT_R, length_unary, kAt_apply, ctxP_envT T V hT hsamp,
    outputPrefix_at U V hV hn hs w (k := 6) (by omega) _ (length_win_Q ha)
      (CLData.guard_mono V hs w (by omega) _ hga),
    outputPrefix_at U V hV hn hs w (k := 6) (by omega) _ (length_win_Q hb)
      (CLData.guard_mono V hs w (by omega) _ hgb), toBits_inj]

include hT hV hn hsamp in
/-- **Consecutive Hide levels**, under the prefix guards at `k` and `k + 1`. -/
theorem hideNextP_spec (w : Bool) (k : ℕ) (hk : k + 1 < 7) (aR bR : BitStr)
    (ha : QQ c lam n ≤ aR.length) (hb : QQ c lam n ≤ bR.length)
    (hga : CLData.Guard V hs w k (CL.ofBits (QQ c lam n) (win aR 0 (QQ c lam n))))
    (hgb : CLData.Guard V hs w (k + 1) (CL.ofBits (QQ c lam n) (win bR 0 (QQ c lam n)))) :
    hideNextP U w k (envT c lam n T, aR, bR) =
      hideNextCons (QQ c lam n) (LL V hs) (regKerGens (QQ c lam n)) w k aR bR := by
  rw [← hideNextConsF_spec]
  have hyb := length_win_Q hb
  have hreg : ∀ i, i ≤ 7 → CLData.Guard V hs w (i - 1)
      (CL.ofBits (QQ c lam n) (win bR 0 (QQ c lam n))) →
      CLData.register U i (CLData.context V lam n (QQ c lam n) w, win bR 0 (QQ c lam n)) =
        maskOf (CLChecks.prefixRegister (LL V hs w) i
          (CL.ofBits (QQ c lam n) (win bR 0 (QQ c lam n)))) := by
    intro i hi hg
    conv_lhs => rw [← toBits_ofBits hyb]
    exact CLData.register_correct U V hV hn hs w hi _ hg
  have hfac : CLData.factor U (k + 1)
      (CLData.context V lam n (QQ c lam n) w, win bR 0 (QQ c lam n)) =
      maskOf ((LL V hs w).factorOfPrefix (k + 1)
        (CL.ofBits (QQ c lam n) (win bR 0 (QQ c lam n)))) := by
    conv_lhs => rw [← toBits_ofBits hyb]
    exact CLData.factor_correct U V hV hn hs w hk _ hgb
  have hgen : CLData.kernelGenerators U (k + 1)
      (CLData.context V lam n (QQ c lam n) w, win bR 0 (QQ c lam n)) =
      (regKerGens (QQ c lam n) _ (CLChecks.stageLinear (LL V hs w) (k + 1)
        (CL.ofBits (QQ c lam n) (win bR 0 (QQ c lam n))))).map CL.toBits := by
    rw [regKerGens_toBits]
    conv_lhs => rw [← toBits_ofBits hyb]
    exact CLData.kernelGenerators_correct U V hV hn hs w hk _ hgb
  simp only [hideNextP, comp_apply, pair_apply, eqB_apply, regOf_apply,
    dA_apply, dB_apply, dE_apply, eQ_apply, envT_Q, length_unary, kAt_apply, ctxP_envT T V hT hsamp,
    outputPrefix_at U V hV hn hs w (k := k) (by omega) _ (length_win_Q ha)
      (CLData.guard_mono V hs w (by omega) _ hga),
    outputPrefix_at U V hV hn hs w (k := k) (by omega) _ (length_win_Q hb)
      (CLData.guard_mono V hs w (by omega) _ hgb),
    hreg (k + 1) (by omega) (CLData.guard_mono V hs w (by omega) _ hgb),
    hreg (k + 2) (by omega) (CLData.guard_mono V hs w (by omega) _ hgb), hfac, hgen, toBits_inj]

theorem envT_clock (c lam n : ℕ) (T : TailoredVerifier 7) :
    (envT c lam n T).1 = unary (ansBound 5 lam n) := rfl
theorem envT_M (c lam n : ℕ) (T : TailoredVerifier 7) :
    (envT c lam n T).2.1 = clamp (T.progs, lam) := rfl
theorem envT_idx (c lam n : ℕ) (T : TailoredVerifier 7) : (envT c lam n T).2.2.1 = 2 ^ n := rfl

include hT hn in
theorem length_win_split_le (aR : BitStr) (o : ℕ) (q : BitStr) (κ : Bool) :
    (win aR o (T.lenOf (2 ^ n) q κ)).length ≤ (2 ^ n) ^ lam :=
  (List.length_take_le _ _).trans (lenOf_le hT ((two_le_exp_index_iff n).mpr hn) q κ)

include hT hV hn hsamp in
/-- **The source game's constraints.** -/
theorem sourceP_spec (aR bR : BitStr) (ha : QQ c lam n ≤ aR.length)
    (hb : QQ c lam n ≤ bR.length) :
    sourceP U (envT c lam n T, aR, bR) =
      sourceCons (QQ c lam n) ((2 ^ n) ^ lam) (srcSplitR T V hs) (srcSplitL T V hs)
        (Typed.srcCons (kk c lam n) (jj c lam n) T V hs) aR bR := by
  rw [← sourceConsF_spec]
  have hrun := lpRun_seven U T hT hn
    (srcQuestion V hs (.introspect, false) (win aR 0 (QQ c lam n)))
    (srcQuestion V hs (.introspect, true) (win bR 0 (QQ c lam n)))
    (win aR (QQ c lam n) (srcSplitR T V hs (.introspect, false) (win aR 0 (QQ c lam n))))
    (win bR (QQ c lam n) (srcSplitR T V hs (.introspect, true) (win bR 0 (QQ c lam n))))
    (length_srcQuestion_le V hV hn hs _ _) (length_srcQuestion_le V hV hn hs _ _)
    (length_win_split_le T hT hn _ _ _ _) (length_win_split_le T hT hn _ _ _ _)
    (c := unary (ansBound 5 lam n)) (by simp)
  simp only [sourceP, comp_apply, pair_apply, qr_apply, regOf_apply, dA_apply, dB_apply,
    dE_apply, eClock_apply, eM_apply, eIdx_apply, eQ_apply, atReg_apply, winF_apply, envT_Q,
    envT_R, envT_clock, envT_M, envT_idx, length_unary,
    splitU_envT U T V hT hV hn hsamp hs _ _ _ (length_win_Q ha),
    splitU_envT U T V hT hV hn hsamp hs _ _ _ (length_win_Q hb),
    srcQP_envT U T V hT hV hn hsamp hs _ _ (length_win_Q ha),
    srcQP_envT U T V hT hV hn hsamp hs _ _ (length_win_Q hb)]
  simp only [srcSplitR, srcSplitL, Typed.srcCons] at hrun ⊢
  rw [hrun]

include hT hV hn hsamp in
/-- **One orientation of the directed checks**, under the readable conditions at both
registers. -/
theorem dirP_spec (t u : AuxType 7 × Bool) (aR bR : BitStr) (ha : QQ c lam n ≤ aR.length)
    (hb : QQ c lam n ≤ bR.length)
    (hGa : Typed.G (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) T V hs t (win aR 0 (QQ c lam n)))
    (hGb : Typed.G (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) T V hs u (win bR 0 (QQ c lam n))) :
    dirP U t u (envT c lam n T, aR, bR) =
      dirAux (QQ c lam n) ((2 ^ n) ^ lam) (srcSplitR T V hs) (srcSplitL T V hs) (LL V hs)
        (regKerGens (QQ c lam n)) (Typed.srcCons (kk c lam n) (jj c lam n) T V hs) t u aR bR := by
  obtain ⟨t, w⟩ := t
  obtain ⟨u, v⟩ := u
  cases t with
  | introspect =>
    cases u with
    | sample =>
      simp only [dirP, dirAux]
      split_ifs with h
      · subst h; exact sampleP_spec U T V hT hV hn hsamp hs w aR bR ha hb
      · rfl
    | read =>
      simp only [dirP, dirAux]
      split_ifs with h
      · subst h; exact readP_spec U T V hT hV hn hsamp hs w aR bR ha hb
      · rfl
    | introspect =>
      cases w <;> cases v <;> first | rfl | exact sourceP_spec U T V hT hV hn hsamp hs aR bR ha hb
    | hide j => cases w <;> cases v <;> rfl
  | sample => cases u <;> cases w <;> cases v <;> rfl
  | read => cases u <;> cases w <;> cases v <;> rfl
  | hide k =>
    cases u with
    | read =>
      simp only [dirP, dirAux]
      split_ifs with h
      · obtain ⟨rfl, hk⟩ := h
        have hk6 : k.val = 6 := by omega
        have hga : CLData.Guard V hs w 6 (CL.ofBits (QQ c lam n) (win aR 0 (QQ c lam n))) := by
          have := hGa.2.1; rw [← hk6]; exact this
        exact hideReadP_spec U T V hT hV hn hsamp hs w aR bR ha hb hga hGb.2.1
      · rfl
    | hide j =>
      simp only [dirP, dirAux]
      split_ifs with h
      · obtain ⟨rfl, hk⟩ := h
        have hgb : CLData.Guard V hs w (k.val + 1)
            (CL.ofBits (QQ c lam n) (win bR 0 (QQ c lam n))) := by
          have := hGb.2.1; rw [hk]; exact this
        exact hideNextP_spec U T V hT hV hn hsamp hs w k.val (by omega) aR bR ha hb hGa.2.1 hgb
      · rfl
    | _ => cases w <;> cases v <;> rfl

theorem auxLenU_envT (t : AuxType 7 × Bool) (aR bR : BitStr) :
    auxLenU t (envT c lam n T, aR, bR) = unary (auxLen (QQ c lam n) ((2 ^ n) ^ lam) t.1) := by
  rw [← auxLenF_spec]
  simp only [auxLenU, comp_apply, pair_apply, qr_apply, const_apply, envT_Q, envT_R]

include hT hV hn hsamp in
/-- **The constraints at a pair of auxiliary labels**, for readable answers of the labels'
readable lengths. -/
theorem auxPairP_spec (t u : AuxType 7 × Bool) (aR bR : BitStr)
    (ha : aR.length = auxLenR (QQ c lam n) ((2 ^ n) ^ lam) t.1)
    (hb : bR.length = auxLenR (QQ c lam n) ((2 ^ n) ^ lam) u.1) :
    auxPairP U t u (envT c lam n T, aR, bR) =
      auxPair (QQ c lam n) ((2 ^ n) ^ lam) (srcSplitR T V hs) (srcSplitL T V hs) (LL V hs)
        (Typed.G (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) T V hs) (regKerGens (QQ c lam n))
        (Typed.srcCons (kk c lam n) (jj c lam n) T V hs) t u aR bR := by
  have ha' : QQ c lam n ≤ aR.length := ha ▸ auxLenR_add_le t.1
  have hb' : QQ c lam n ≤ bR.length := hb ▸ auxLenR_add_le u.1
  have hGa := GP_envT U T V hT hV hn hsamp hs t _ (length_win_Q ha')
  have hGb := GP_envT U T V hT hV hn hsamp hs u _ (length_win_Q hb')
  simp only [auxPairP, comp_apply, pair_apply, andOf_apply, atReg_apply, regOf_apply, dA_apply,
    dB_apply, envT_Q, length_unary, const_apply, auxPairF_apply, auxLenU_envT, swapD_apply]
  rw [auxPair]
  by_cases hg :
      Typed.G (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) T V hs t (win aR 0 (QQ c lam n)) ∧
      Typed.G (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) T V hs u (win bR 0 (QQ c lam n))
  · have hb1 : (GP U t (envT c lam n T, win aR 0 (QQ c lam n)) &&
        GP U u (envT c lam n T, win bR 0 (QQ c lam n))) = true := by
      rw [Bool.and_eq_true, hGa, hGb]; exact hg
    rw [hb1, if_pos rfl, if_pos hg, sameP_spec U T V hT hV hn hsamp hs t aR bR ha' hb',
      dirP_spec U T V hT hV hn hsamp hs t u aR bR ha' hb' hg.1 hg.2,
      dirP_spec U T V hT hV hn hsamp hs u t bR aR hb' ha' hg.2 hg.1]
    simp only [decide_eq_true_eq]
  · have hb1 : (GP U t (envT c lam n T, win aR 0 (QQ c lam n)) &&
        GP U u (envT c lam n T, win bR 0 (QQ c lam n))) = false := by
      rw [← Bool.not_eq_true, Bool.and_eq_true, hGa, hGb]; exact hg
    rw [hb1, if_neg (by simp), if_neg hg]

end Correct

end MIPRE.Tailored.Intro.LpIntro

end
end

/- MIPRE.Background.Tailored.Intro.Sound -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Soundness of the tailored presentation of the introspection verifier

The typed tailored data of the introspection verifier at its canonical parameters (`tdata`), and
the soundness half of the presentation: on every edge, a pair of answers it accepts decodes
(`decT`, through the kernel's parsed answers) to a pair the typed predicate of the reference
verifier accepts (`tdata_sound`). The constraints say that the readable conditions hold and the
kernel's semantic check accepts (`Typed.consL_iff`); the kernel's completeness
(`DecisionKernel.program_complete`) turns that into acceptance by the kernel program on the
re-encoded answers, which is the typed predicate (`raw_accepts_iff`). Then
`valStar_presented_le` bounds the value of the detyped tailored game by that of the reference
verifier's detyped game (`valStar_tpresented_le`).
-/

namespace MIPRE.Tailored.Intro.Sound

open Cost CL MIPRE.SAT MIPRE.Introspection MIPRE.QLD SourceCompiler PauliSamplerParameters
open DecisionCompiler Typed Classical

variable (c : ℕ) (hc : 1 ≤ c) (hc2 : 2 ≤ c) (he : Even c) (lam n : ℕ)
  (T : TailoredVerifier 7) (V : Verifier 7) (hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n)
  (kg : ∀ S : Finset (Fin (registerBits c lam n)), CL.RegLinear 𝔽₂ S →
    List (Fin (registerBits c lam n) → 𝔽₂))

/-- The typed tailored data of the introspection verifier at its canonical parameters. -/
noncomputable def tdata :
    TypedData DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)) where
  lenR t := Typed.lenR (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) t
  lenL t := Typed.len (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) t -
    Typed.lenR (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) t
  cons u v aR bR := consL (fieldBits c lam n) (fieldBits_pos c lam n) (fieldBits_odd he lam n)
    (selectorBits c lam n) (CanonicalGame.divides c hc lam n) ((2 ^ n) ^ lam) T V hs kg u.1 v.1
    (toBits u.2) (toBits v.2) aR bR

/-- The decoding of a typed tailored answer: the kernel's parsed answer read off the layout,
re-encoded as the kernel's bytes. -/
noncomputable def decT (q : CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n))) (tb : BitStr) :
    Verifier.Answers (outerBound c lam n) :=
  CanonicalComplete.encodeAnswer c hc2 lam n
    (parsedT (fieldBits c lam n) (fieldBits_pos c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam)
      T V hs q.1 tb)

theorem lenR_le_len (k j R : ℕ) (t : DecisionKernel.Label) :
    Typed.lenR k j R t ≤ Typed.len k j R t := by
  rcases t with p | ⟨t, w⟩
  · simp only [Typed.lenR, Typed.len, PauliCons.pauliLenR]
    split_ifs <;> omega
  · cases t <;> simp [Typed.lenR, Typed.len, auxLenR, auxLen] <;> omega

/-- The readable conditions give the kernel's prefix guard and source-output condition. -/
theorem guards_of_readOK {k : ℕ} {hk : 1 ≤ k} [NeZero k] {j R : ℕ} {T : TailoredVerifier 7}
    {V : Verifier 7} {hs : V.sampler.dim (2 ^ n) ≤ 2 ^ 2 ^ j * k} {u : DecisionKernel.Label}
    {a : BitStr} (ha : a.length = Typed.len k j R u) (h : readOK k j R T V hs u a) :
    PrefixGuard.holds (AuxiliaryDecision.padded V hs) u (parsedT k hk j R T V hs u a) ∧
      AuxiliaryDecision.sourceOutput (V.sampler.dim (2 ^ n)) u
        (DecisionKernel.Answer.toRaw (shoupBinField k hk) (parsedT k hk j R T V hs u a)) := by
  rcases u with p | ⟨t, w⟩
  · exact ⟨trivial, trivial⟩
  · obtain ⟨-, hp, hsrc⟩ := h
    have hQ : 0 + Q k j ≤ a.length := by
      rw [ha]; cases t <;> simp [Typed.len, auxLen] <;> omega
    cases t with
    | introspect =>
      refine ⟨trivial, ?_⟩
      change SourceCompiler.InSource _ (toBits (reg (Q k j) a 0))
      rw [toBits_reg hQ]
      exact hsrc rfl
    | sample => exact ⟨trivial, trivial⟩
    | read => exact ⟨hp, trivial⟩
    | hide i => exact ⟨hp, trivial⟩

/-- The Pauli answers read off the layout are formatted. -/
theorem pauliFormatted_parsedT {k : ℕ} {hk : 1 ≤ k} [NeZero k] {hodd : Odd k} {j R : ℕ}
    {T : TailoredVerifier 7} {V : Verifier 7} {hs : V.sampler.dim (2 ^ n) ≤ 2 ^ 2 ^ j * k}
    (u : DecisionKernel.Label) (x a : BitStr) :
    DecisionKernel.Answer.PauliFormatted k hk hodd j (2 ^ 2 ^ j * k) R u x
      (parsedT k hk j R T V hs u a) := by
  intro t c' hu hc
  subst hu
  simp only [parsedT, ParsedAnswer.pauli.injEq] at hc
  subst hc
  exact DecisionKernel.Answer.pauliDecode_format k hk hodd j t x a

set_option maxRecDepth 4096 in
variable {c hc hc2 he lam n T V hs kg} in
/-- **Soundness on the edges**: a pair of answers the typed tailored data accepts decodes to a
pair the reference verifier's typed predicate accepts. -/
theorem tdata_sound (hkg : KerGens (registerBits c lam n) kg) (hacc : AcceptsAsInput T V n)
    (U : ClockedUniversalMachine) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (u v : CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n))) (ta tb : BitStr)
    (h : (tdata c hc he lam n T V hs kg).Accepts u v ta tb) :
    rawPredicate c hc he U (V.sampler.prog, V.decider.prog) lam n u v
      (decT c hc2 lam n T V hs u ta) (decT c hc2 lam n T V hs v tb) = true := by
  obtain ⟨hla, hlb, hcons⟩ := h
  have hla' : ta.length = Typed.len (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) u.1 := by
    rw [hla]; exact Nat.add_sub_cancel' (lenR_le_len _ _ _ _)
  have hlb' : tb.length = Typed.len (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) v.1 := by
    rw [hlb]; exact Nat.add_sub_cancel' (lenR_le_len _ _ _ _)
  obtain ⟨hra, hrb, hchk⟩ := (consL_iff hkg hacc u.1 v.1 (toBits u.2) (toBits v.2) ta tb
    hla' hlb').1 hcons
  obtain ⟨hga, hsa⟩ := guards_of_readOK n (hk := fieldBits_pos c lam n) hla' hra
  obtain ⟨hgb, hsb⟩ := guards_of_readOK n (hk := fieldBits_pos c lam n) hlb' hrb
  change (rawGame c hc he U (V.sampler.prog, V.decider.prog) lam n).D u v _ _ = true
  rw [raw_accepts_iff c hc he U V hV]
  have hR := originalBound_three_le_registerBits hc2 lam n
  rw [originalBound_eq] at hR ⊢
  exact DecisionKernel.program_complete U V hV hn (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n) (selectorBits c lam n) (selectorBits_le_fieldBits hc lam n)
    (CanonicalGame.divides c hc lam n) hs (four_le_registerBits hc2 lam n) hR u.1 v.1
    (toBits u.2) (toBits v.2) (length_toBits _) (length_toBits _) _ _
    (pauliFormatted_parsedT n _ _ _) (pauliFormatted_parsedT n _ _ _) hga hgb hsa hsb hchk

/-- The reference verifier's detyped game at index `n`. -/
noncomputable abbrev H (U : ClockedUniversalMachine) (V : Verifier 7) :=
  CL.Detyping.game graph (CL.Detyping.DeciderProgram.sourceFamily (extendedSampler c hc he lam) n)
    (rawPredicate c hc he U (V.sampler.prog, V.decider.prog) lam n)

set_option maxRecDepth 4096 in
variable {c hc he lam n T V hs kg} in
include hc2 in
/-- **Soundness of the presentation**: the detyped tailored game has `val*` at most the quantum
value of the reference verifier's detyped game. -/
theorem valStar_tpresented_le (hkg : KerGens (registerBits c lam n) kg)
    (hacc : AcceptsAsInput T V n) (U : ClockedUniversalMachine) (hV : V.IsBounded lam)
    (hn : 1 ≤ n) :
    (presented graph (H c hc he lam n U V) (tdata c hc he lam n T V hs kg)).valStar ≤
      quantumValue (H c hc he lam n U V) :=
  valStar_presented_le graph (H c hc he lam n U V)
    (rawPredicate c hc he U (V.sampler.prog, V.decider.prog) lam n) (fun _ _ _ _ => rfl)
    (tdata c hc he lam n T V hs kg) (decT c hc2 lam n T V hs) ⟨[], by simp⟩
    fun u v a b _ h => tdata_sound (hc2 := hc2) hkg hacc U hV hn u v a b h

end MIPRE.Tailored.Intro.Sound

end

/- MIPRE.Background.Tailored.Intro.HonestBits -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# The measurement of the honest strategy at a typed question

The honest strategy of the guarded game (`HonestChain.canonical`) measures, at a typed question
`(w, (p, z))`, the honest binary operator of the label `p` (`BinaryComplete.op`), relabelled to
the binary Weyl coordinates of the answers (`AuxiliaryQuotient.answerEquiv`) and conjugated by
the numbering of its space (`canonical_M`). This file reduces a bit of its outcome to a bit of
the honest Pauli measurement (`QLD.Honest.answerOp`, at a Pauli label) or of the honest auxiliary
measurement (`Honest.auxOp`, at an auxiliary label), whose bits
`MIPRE.Tailored.Intro.HonestPauli` and `MIPRE.Tailored.Intro.HonestAux` compute.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.HonestChain

open Cost MIPRE.CL MIPRE.Introspection MIPRE.Introspection.CanonicalGame
open MIPRE.Introspection.DecisionCompiler MIPRE.Introspection.SourceCompiler
open MIPRE.Introspection.PauliSamplerParameters MIPRE.Introspection.AnswerParser
open scoped Kronecker

attribute [local instance] power_neZero

variable {c : ℕ} (W : Verifier 7) {lam n : ℕ}
  (RW : SyncStrategy (W.game (2 ^ n) ((2 ^ n) ^ lam)).doubled)
  (hc1 : 1 ≤ c) (he : Even c) (hs : W.sampler.dim (2 ^ n) ≤ registerBits c lam n)

/-- **The honest measurement at a typed question.** -/
theorem canonical_M (w : Bool) (p : QuestionType QLD.Ty 7)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (a : CanonicalComplete.Answer c lam n) :
    (canonical W RW hc1 he hs).P.M (w, (p, z)) a =
      (BinaryComplete.op (d := 1) (family W hs) (decider W hs) (reindexed W RW hs)
        (divides c hc1 lam n) (basis c he lam n) (family_supported W hs)
        (ExplicitGame.questionEquiv (permutation c lam n) (basis c he lam n) (p, z))
        (AuxiliaryQuotient.answerEquiv (numbering c lam n) a)).submatrix
        (Fintype.equivFin (BinaryComplete.Space (family W hs) (decider W hs)
          (reindexed W RW hs))).symm
        (Fintype.equivFin (BinaryComplete.Space (family W hs) (decider W hs)
          (reindexed W RW hs))).symm := rfl

/-- **A bit of the honest measurement at a typed question is a bit of the binary operator**, read
through the relabelling of the answers. -/
theorem isXBit_canonical (w : Bool) (p : QuestionType QLD.Ty 7)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (g : CanonicalComplete.Answer c lam n → Bool)
    (h : IsXBit (BinaryComplete.op (d := 1) (family W hs) (decider W hs) (reindexed W RW hs)
        (divides c hc1 lam n) (basis c he lam n) (family_supported W hs)
        (ExplicitGame.questionEquiv (permutation c lam n) (basis c he lam n) (p, z)))
      (g ∘ (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm)) :
    IsXBit ((canonical W RW hc1 he hs).P.M (w, (p, z))) g := by
  rw [show (canonical W RW hc1 he hs).P.M (w, (p, z)) = _ from
    funext (canonical_M W RW hc1 he hs w p z)]
  refine IsXBit.submatrix_equiv ?_ _
  unfold IsXBit at h ⊢
  exact (congrArg IsSignedPerm (bitObs_comp_equiv' _ _ _)).mpr h

theorem isZBit_canonical (w : Bool) (p : QuestionType QLD.Ty 7)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (g : CanonicalComplete.Answer c lam n → Bool)
    (h : IsZBit (BinaryComplete.op (d := 1) (family W hs) (decider W hs) (reindexed W RW hs)
        (divides c hc1 lam n) (basis c he lam n) (family_supported W hs)
        (ExplicitGame.questionEquiv (permutation c lam n) (basis c he lam n) (p, z)))
      (g ∘ (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm)) :
    IsZBit ((canonical W RW hc1 he hs).P.M (w, (p, z))) g := by
  rw [show (canonical W RW hc1 he hs).P.M (w, (p, z)) = _ from
    funext (canonical_M W RW hc1 he hs w p z)]
  refine IsZBit.submatrix_equiv ?_ _
  unfold IsZBit at h ⊢
  exact ⟨(congrArg IsSignedPerm (bitObs_comp_equiv' _ _ _)).mpr h.1,
    (congrArg Matrix.IsDiag (bitObs_comp_equiv' _ _ _)).mpr h.2⟩

/-! ## Pauli labels -/

theorem pauli_injective {V A PA : Type*} :
    Function.Injective (ParsedAnswer.pauli : PA → ParsedAnswer V A PA) :=
  fun x y h => by cases h; rfl

theorem parsedPauliOp_eq_extend {I V A PA : Type*} [Fintype I] [DecidableEq I]
    (M : PA → Matrix I I ℂ) :
    Honest.parsedPauliOp (V := V) (A := A) M = Function.extend ParsedAnswer.pauli M 0 := by
  funext a
  cases a with
  | pauli a =>
    exact (pauli_injective.extend_apply M 0 a).symm
  | _ =>
    rw [Function.extend_apply' _ _ _ (by rintro ⟨_, h⟩; cases h)]
    rfl

/-- The `i`-th bit of the tailored encoding of an answer of the guarded game. -/
def fbit (hc : 2 ≤ c) (R : ℕ) (splitR : AuxType 7 × Bool → BitStr → ℕ)
    (p : QuestionType QLD.Ty 7) (i : ℕ) (a : CanonicalComplete.Answer c lam n) : Bool :=
  (enc (registerBits c lam n) R splitR p (CanonicalComplete.encodeAnswer c hc lam n a).1).getD
    i false

theorem fbit_pauli (hc : 2 ≤ c) (R : ℕ) (splitR : AuxType 7 × Bool → BitStr → ℕ)
    (T : QLD.Ty) (i : ℕ) (a : QLD.Answer (field c lam n).carrier (registerPower c lam n) 1) :
    fbit (lam := lam) (n := n) hc R splitR (.inl T) i (.pauli a) =
      answerBit (fieldBits_pos c lam n) i a := rfl

/-- **At a Pauli label every bit is a signed permutation.** -/
theorem isXBit_canonical_pauli (hc : 2 ≤ c) (R : ℕ) (splitR : AuxType 7 × Bool → BitStr → ℕ)
    (w : Bool) (T : QLD.Ty) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (i : ℕ) :
    IsXBit ((canonical W RW hc1 he hs).P.M (w, (.inl T, z))) (fbit hc R splitR (.inl T) i) := by
  apply isXBit_canonical
  unfold IsXBit
  change IsSignedPerm (bitObs (Honest.parsedPauliOp _) _)
  rw [parsedPauliOp_eq_extend, bitObs_extend _ pauli_injective]
  exact ((isXBit_answerOp (fieldBits_pos c lam n) (divides c hc1 lam n) _ i).kronecker_one
    (Ω' := Fin (reindexed W RW hs).d)).submatrix_equiv _

/-- **At the `(Pauli, Z)` label every bit is a `±1` diagonal.** -/
theorem isZBit_canonical_pauliZ (hc : 2 ≤ c) (R : ℕ) (splitR : AuxType 7 × Bool → BitStr → ℕ)
    (w : Bool) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (i : ℕ) :
    IsZBit ((canonical W RW hc1 he hs).P.M (w, (.inl (.pauli .Z), z)))
      (fbit hc R splitR (.inl (.pauli .Z)) i) := by
  apply isZBit_canonical
  unfold IsZBit
  change IsSignedPerm (bitObs (Honest.parsedPauliOp _) _) ∧
    (bitObs (Honest.parsedPauliOp _) _).IsDiag
  rw [parsedPauliOp_eq_extend, bitObs_extend _ pauli_injective]
  exact ((isZBit_answerOp_pauliZ (fieldBits_pos c lam n) (divides c hc1 lam n) i).kronecker_one
    (Ω' := Fin (reindexed W RW hs).d)).submatrix_equiv _

/-! ## The input's answer bits

The honest strategy measures the input's strategy `RW` at the question read off the register.
What it needs of `RW`: its answer bits are signed permutations, diagonal below the readable
length the tailored verifier `V` assigns to the question. -/

section Input

variable (V : TailoredVerifier 7) (R : ℕ)

/-- The input's readable answer slot `j`: the `j`-th answer bit below the readable length, `0`
above. -/
theorem isZBit_input_readable
    (hZ : ∀ p j, j < V.lenOf (2 ^ n) (toBits p.2) false →
      IsZBit (RW.P.M p) fun a => a.1.getD j false) (p : Bool × W.Questions (2 ^ n)) (j : ℕ) :
    IsZBit (RW.P.M p) fun a =>
      if j < V.lenOf (2 ^ n) (toBits p.2) false then a.1.getD j false else false := by
  by_cases h : j < V.lenOf (2 ^ n) (toBits p.2) false
  · simp only [h, ↓reduceIte]
    exact hZ p j h
  · simp only [h, ↓reduceIte]
    exact isZBit_const (RW.isPVMIn p) false

theorem toBits_getD {Q : ℕ} (v : Fin Q → 𝔽₂) (j : ℕ) :
    (toBits v).getD j false = if h : j < Q then decide (v ⟨j, h⟩ = 1) else false := by
  split_ifs with h
  · simp [toBits, List.getD_eq_getElem?_getD, h]
  · simp [toBits, List.getD_eq_getElem?_getD, h]

/-- **The bits of an Introspect or Sample answer, at a fixed register, as bits of the input's
answer.** -/
theorem isXBit_pair_input {t : AuxType 7 × Bool} (ht : t.1 = .introspect ∨ t.1 = .sample)
    (splitR : AuxType 7 × Bool → BitStr → ℕ)
    (hX : ∀ p j, IsXBit (RW.P.M p) fun a => a.1.getD j false)
    (hZ : ∀ p j, j < V.lenOf (2 ^ n) (toBits p.2) false →
      IsZBit (RW.P.M p) fun a => a.1.getD j false)
    (p : Bool × W.Questions (2 ^ n)) {yb : BitStr} (hyb : yb.length = registerBits c lam n)
    (hsp : splitR t yb = V.lenOf (2 ^ n) (toBits p.2) false)
    (hR : V.lenOf (2 ^ n) (toBits p.2) false ≤ R) (i : ℕ) :
    IsXBit (RW.P.M p) (fun α => (enc (registerBits c lam n) R splitR (P := QLD.Ty)
      (.inr t) (pairBits yb α.1)).getD i false) ∧
    (i < registerBits c lam n + R → IsZBit (RW.P.M p) (fun α => (enc (registerBits c lam n)
      R splitR (P := QLD.Ty) (.inr t) (pairBits yb α.1)).getD i false)) := by
  simp only [getD_enc_pair ht hyb (hsp ▸ hR), hsp]
  by_cases h1 : i < registerBits c lam n
  · simp only [h1, ↓reduceIte]
    exact ⟨(isZBit_const (RW.isPVMIn p) _).isXBit, fun _ => isZBit_const (RW.isPVMIn p) _⟩
  · by_cases h2 : i - registerBits c lam n < R
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨(isZBit_input_readable W RW V hZ p _).isXBit,
        fun _ => isZBit_input_readable W RW V hZ p _⟩
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨hX p _, fun h => absurd h (by omega)⟩

/-- **The bits of a Read answer outside its dual register, at a fixed register, as bits of the
input's answer.** -/
theorem isXBit_read_input {w : Bool} (splitR : AuxType 7 × Bool → BitStr → ℕ)
    (hX : ∀ p j, IsXBit (RW.P.M p) fun a => a.1.getD j false)
    (hZ : ∀ p j, j < V.lenOf (2 ^ n) (toBits p.2) false →
      IsZBit (RW.P.M p) fun a => a.1.getD j false)
    (p : Bool × W.Questions (2 ^ n)) {yb ypb : BitStr} (hyb : yb.length = registerBits c lam n)
    (hypb : ypb.length = registerBits c lam n)
    (hsp : splitR (.read, w) yb = V.lenOf (2 ^ n) (toBits p.2) false)
    (hR : V.lenOf (2 ^ n) (toBits p.2) false ≤ R) (i : ℕ)
    (hi : ¬(¬i < registerBits c lam n ∧ ¬i - registerBits c lam n < R ∧
      i - registerBits c lam n - R < registerBits c lam n)) :
    IsXBit (RW.P.M p) (fun α => (enc (registerBits c lam n) R splitR (P := QLD.Ty)
      (.inr (.read, w)) (tripleBits yb ypb α.1)).getD i false) ∧
    (i < registerBits c lam n + R → IsZBit (RW.P.M p) (fun α => (enc (registerBits c lam n)
      R splitR (P := QLD.Ty) (.inr (.read, w)) (tripleBits yb ypb α.1)).getD i false)) := by
  simp only [getD_enc_read hyb hypb (hsp ▸ hR), hsp]
  by_cases h1 : i < registerBits c lam n
  · simp only [h1, ↓reduceIte]
    exact ⟨(isZBit_const (RW.isPVMIn p) _).isXBit, fun _ => isZBit_const (RW.isPVMIn p) _⟩
  · by_cases h2 : i - registerBits c lam n < R
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨(isZBit_input_readable W RW V hZ p _).isXBit,
        fun _ => isZBit_input_readable W RW V hZ p _⟩
    · have h3 : ¬i - registerBits c lam n - R < registerBits c lam n := fun h3 => hi ⟨h1, h2, h3⟩
      simp only [h1, h2, h3, ↓reduceIte]
      exact ⟨hX p _, fun h => absurd h (by omega)⟩

end Input

/-! ## Auxiliary labels -/

theorem isXBit_canonical_aux (w' : Bool) (t : AuxType 7 × Bool)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (g : CanonicalComplete.Answer c lam n → Bool)
    (h : IsXBit (Honest.auxOp (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
        (family W hs) (decider W hs) (reindexed W RW hs) (family_supported W hs) t)
      (g ∘ (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm)) :
    IsXBit ((canonical W RW hc1 he hs).P.M (w', (.inr t, z))) g :=
  isXBit_canonical W RW hc1 he hs w' (.inr t) z g h.kronecker_one

theorem isZBit_canonical_aux (w' : Bool) (t : AuxType 7 × Bool)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (g : CanonicalComplete.Answer c lam n → Bool)
    (h : IsZBit (Honest.auxOp (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
        (family W hs) (decider W hs) (reindexed W RW hs) (family_supported W hs) t)
      (g ∘ (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm)) :
    IsZBit ((canonical W RW hc1 he hs).P.M (w', (.inr t, z))) g :=
  isZBit_canonical W RW hc1 he hs w' (.inr t) z g h.kronecker_one

section Labels

variable (V : TailoredVerifier 7) (hc : 2 ≤ c)
  (hlen : ∀ p a, RW.P.M p a ≠ 0 →
    a.1.length = V.lenOf (2 ^ n) (toBits p.2) false + V.lenOf (2 ^ n) (toBits p.2) true)
  (hX : ∀ p j, IsXBit (RW.P.M p) fun a => a.1.getD j false)
  (hZ : ∀ p j, j < V.lenOf (2 ^ n) (toBits p.2) false →
    IsZBit (RW.P.M p) fun a => a.1.getD j false)

include hlen in
/-- The input's readable length is at most the answer bound: some answer has a nonzero
projection, and it has the input's length. -/
theorem lenOf_le (p : Bool × W.Questions (2 ^ n)) (κ : Bool) :
    V.lenOf (2 ^ n) (toBits p.2) κ ≤ (2 ^ n) ^ lam := by
  obtain ⟨α, hα⟩ : ∃ α, RW.P.M p α ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RW.P.normalized p
    simp only [h, Finset.sum_const_zero] at h1
    have : (0 : Matrix (Fin RW.d) (Fin RW.d) ℂ) ⟨0, RW.d_pos⟩ ⟨0, RW.d_pos⟩ =
        (1 : Matrix (Fin RW.d) (Fin RW.d) ℂ) ⟨0, RW.d_pos⟩ ⟨0, RW.d_pos⟩ := by rw [h1]
    simp at this
  have h1 := hlen p α hα
  have h2 := α.2
  cases κ <;> omega

theorem srcSplitR_eq (t : AuxType 7 × Bool) (ht : t.1 ≠ .sample)
    (y : Fin (registerBits c lam n) → 𝔽₂) :
    srcSplitR V W hs t (toBits y) =
      V.lenOf (2 ^ n) (toBits (pull (AuxiliaryProgram.firstEmbedding hs) y)) false := by
  obtain ⟨t, w⟩ := t
  cases t <;> simp_all [srcSplitR, srcQuestion]

theorem srcSplitR_sample (w : Bool) (y : Fin (registerBits c lam n) → 𝔽₂) :
    srcSplitR V W hs (.sample, w) (toBits y) =
      V.lenOf (2 ^ n) (toBits (pull (AuxiliaryProgram.firstEmbedding hs)
        ((AuxiliaryDecision.padded W hs w).eval y))) false := by
  simp [srcSplitR, srcQuestion]

theorem reindexed_M (w : Bool)
    (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    (reindexed W RW hs).P.M (w, y) =
      RW.P.M (w, pull (AuxiliaryProgram.firstEmbedding hs)
        ((reindexEquiv (numbering c lam n)).symm y)) := rfl

theorem fbit_pair (splitR : AuxType 7 × Bool → BitStr → ℕ) (t : AuxType 7 × Bool) (i : ℕ)
    (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    (fun α : Verifier.Answers ((2 ^ n) ^ lam) => (fbit hc ((2 ^ n) ^ lam) splitR (.inr t) i ∘
      (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm) (.pair y α)) =
      fun α => (enc (registerBits c lam n) ((2 ^ n) ^ lam) splitR (P := QLD.Ty) (.inr t)
        (pairBits (toBits ((reindexEquiv (numbering c lam n)).symm y)) α.1)).getD i false := rfl

include hlen hX hZ in
/-- **The bits at an Introspect label.** -/
theorem bits_introspect (w' w : Bool) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (i : ℕ) :
    IsXBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.introspect, w), z)))
      (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.introspect, w)) i) ∧
    (i < registerBits c lam n + (2 ^ n) ^ lam →
      IsZBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.introspect, w), z)))
        (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.introspect, w)) i)) := by
  have key := fun y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n) =>
    isXBit_pair_input W RW V ((2 ^ n) ^ lam) (t := (.introspect, w)) (Or.inl rfl)
      (srcSplitR V W hs) hX hZ
      (w, pull (AuxiliaryProgram.firstEmbedding hs) ((reindexEquiv (numbering c lam n)).symm y))
      (yb := toBits ((reindexEquiv (numbering c lam n)).symm y)) (length_toBits _)
      (srcSplitR_eq W hs V _ (by simp) _) (lenOf_le W RW V hlen _ _) i
  refine ⟨isXBit_canonical_aux W RW _ he hs w' _ z _ ?_,
    fun hi => isZBit_canonical_aux W RW _ he hs w' _ z _ ?_⟩
  · change IsXBit (Honest.parsedCoreOp
      (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
      (family W hs) (decider W hs) (reindexed W RW hs) (false, w)) _
    refine isXBit_parsedCoreOp (family W hs) (decider W hs) (reindexed W RW hs) (false, w) _
      fun y => ?_
    rw [show Honest.originalQuestion (family W hs) (false, w) y = y from rfl, reindexed_M,
      fbit_pair hc]
    exact (key y).1
  · change IsZBit (Honest.parsedCoreOp
      (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
      (family W hs) (decider W hs) (reindexed W RW hs) (false, w)) _
    refine isZBit_parsedCoreOp (family W hs) (decider W hs) (reindexed W RW hs) (false, w) _
      fun y => ?_
    rw [show Honest.originalQuestion (family W hs) (false, w) y = y from rfl, reindexed_M,
      fbit_pair hc]
    exact (key y).2 hi

set_option backward.isDefEq.respectTransparency false in
theorem family_eval_symm (w : Bool)
    (z : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    (reindexEquiv (numbering c lam n)).symm ((family W hs w).eval z) =
      (AuxiliaryDecision.padded W hs w).eval ((reindexEquiv (numbering c lam n)).symm z) := by
  change (reindexEquiv (numbering c lam n)).symm
    (((AuxiliaryDecision.padded W hs w).reindex (numbering c lam n)).eval z) = _
  rw [CLFun.eval_reindex', LinearEquiv.symm_apply_apply]

include hlen hX hZ in
/-- **The bits at a Sample label.** -/
theorem bits_sample (w' w : Bool) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (i : ℕ) :
    IsXBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.sample, w), z)))
      (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.sample, w)) i) ∧
    (i < registerBits c lam n + (2 ^ n) ^ lam →
      IsZBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.sample, w), z)))
        (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.sample, w)) i)) := by
  have key := fun y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n) =>
    isXBit_pair_input W RW V ((2 ^ n) ^ lam) (t := (.sample, w)) (Or.inr rfl)
      (srcSplitR V W hs) hX hZ
      (w, pull (AuxiliaryProgram.firstEmbedding hs)
        ((reindexEquiv (numbering c lam n)).symm ((family W hs w).eval y)))
      (yb := toBits ((reindexEquiv (numbering c lam n)).symm y)) (length_toBits _)
      ((srcSplitR_sample W hs V w _).trans (congrArg (fun v => V.lenOf (2 ^ n)
        (toBits (pull (AuxiliaryProgram.firstEmbedding hs) v)) false)
          (family_eval_symm W hs w y).symm)) (lenOf_le W RW V hlen _ _) i
  refine ⟨isXBit_canonical_aux W RW _ he hs w' _ z _ ?_,
    fun hi => isZBit_canonical_aux W RW _ he hs w' _ z _ ?_⟩
  · change IsXBit (Honest.parsedCoreOp
      (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
      (family W hs) (decider W hs) (reindexed W RW hs) (true, w)) _
    refine isXBit_parsedCoreOp (family W hs) (decider W hs) (reindexed W RW hs) (true, w) _
      fun y => ?_
    rw [show Honest.originalQuestion (family W hs) (true, w) y = (family W hs w).eval y from rfl,
      reindexed_M, fbit_pair hc]
    exact (key y).1
  · change IsZBit (Honest.parsedCoreOp
      (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
      (family W hs) (decider W hs) (reindexed W RW hs) (true, w)) _
    refine isZBit_parsedCoreOp (family W hs) (decider W hs) (reindexed W RW hs) (true, w) _
      fun y => ?_
    rw [show Honest.originalQuestion (family W hs) (true, w) y = (family W hs w).eval y from rfl,
      reindexed_M, fbit_pair hc]
    exact (key y).2 hi

theorem length_toBits_symm (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    (toBits ((reindexEquiv (numbering c lam n)).symm y)).length = registerBits c lam n :=
  length_toBits _

theorem encodeAnswer_read (y yp : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n))
    (α : Verifier.Answers ((2 ^ n) ^ lam)) :
    (CanonicalComplete.encodeAnswer c hc lam n
      ((AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm (.read y yp α))).1 =
      tripleBits (toBits ((reindexEquiv (numbering c lam n)).symm y))
        (toBits ((reindexEquiv (numbering c lam n)).symm yp)) α.1 := rfl

theorem encodeAnswer_hide
    (y yp x : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    (CanonicalComplete.encodeAnswer c hc lam n
      ((AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm (.hide y yp x))).1 =
      tripleBits (toBits ((reindexEquiv (numbering c lam n)).symm y))
        (toBits ((reindexEquiv (numbering c lam n)).symm yp))
        (toBits ((reindexEquiv (numbering c lam n)).symm x)) := rfl

/-- A bit of a reindexed register is a coordinate functional. -/
theorem toBits_symm_getD (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n))
    (j : ℕ) (hj : j < registerBits c lam n) :
    (toBits ((reindexEquiv (numbering c lam n)).symm y)).getD j false =
      decide (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2)
        (numbering c lam n ⟨j, hj⟩) y = 1) := by
  rw [toBits_getD, dif_pos (show j < 2 ^ registerPower c lam n * fieldBits c lam n from hj)]
  rfl

include hlen hX hZ in
/-- **The bits at a Read label.** -/
theorem bits_read (w' w : Bool) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (i : ℕ) :
    IsXBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.read, w), z)))
      (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.read, w)) i) ∧
    (i < registerBits c lam n + (2 ^ n) ^ lam →
      IsZBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.read, w), z)))
        (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.read, w)) i)) := by
  have hsR : ∀ y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n),
      srcSplitR V W hs (.read, w) (toBits ((reindexEquiv (numbering c lam n)).symm y)) ≤
        (2 ^ n) ^ lam := fun y => by
    exact (srcSplitR_eq W hs V (.read, w) (by simp) _).le.trans
      (lenOf_le W RW V hlen (w, _) false)
  by_cases hyp : ¬i < registerBits c lam n ∧ ¬i - registerBits c lam n < (2 ^ n) ^ lam ∧
      i - registerBits c lam n - (2 ^ n) ^ lam < registerBits c lam n
  · obtain ⟨h1, h2, h3⟩ := hyp
    refine ⟨isXBit_canonical_aux W RW _ he hs w' _ z _ ?_, fun hi => absurd hi (by omega)⟩
    change IsXBit (Honest.parsedReadOp
        (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
      (family W hs) (decider W hs) (reindexed W RW hs) w (family_supported W hs w)) _
    refine isXBit_parsedReadOp_dual (family W hs) (decider W hs) (reindexed W RW hs) w
      (family_supported W hs w) _ (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2)
        (numbering c lam n ⟨_, h3⟩)) fun y yp α => ?_
    dsimp only [Function.comp, fbit]
    rw [encodeAnswer_read hc, getD_enc_read (length_toBits_symm _) (length_toBits_symm _) (hsR y)]
    simp only [h1, h2, h3, ↓reduceIte]
    exact toBits_symm_getD _ _ h3
  · have hF : ∀ (y yp : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n))
        (α : Verifier.Answers ((2 ^ n) ^ lam)),
        (enc (registerBits c lam n) ((2 ^ n) ^ lam) (srcSplitR V W hs) (P := QLD.Ty)
          (.inr (.read, w)) (tripleBits (toBits ((reindexEquiv (numbering c lam n)).symm y))
            (toBits ((reindexEquiv (numbering c lam n)).symm yp)) α.1)).getD i false =
        (enc (registerBits c lam n) ((2 ^ n) ^ lam) (srcSplitR V W hs) (P := QLD.Ty)
          (.inr (.read, w)) (tripleBits (toBits ((reindexEquiv (numbering c lam n)).symm y))
            (toBits ((reindexEquiv (numbering c lam n)).symm 0)) α.1)).getD i false := by
      intro y yp α
      rw [getD_enc_read (length_toBits_symm _) (length_toBits_symm _) (hsR y),
        getD_enc_read (length_toBits_symm _) (length_toBits_symm _) (hsR y)]
      by_cases h1 : i < registerBits c lam n
      · simp only [h1, ↓reduceIte]
      by_cases h2 : i - registerBits c lam n < (2 ^ n) ^ lam
      · simp only [h1, h2, ↓reduceIte]
      by_cases h3 : i - registerBits c lam n - (2 ^ n) ^ lam < registerBits c lam n
      · exact absurd ⟨h1, h2, h3⟩ hyp
      · simp only [h1, h2, h3, ↓reduceIte]
    have key := fun y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n) =>
      isXBit_read_input W RW V ((2 ^ n) ^ lam) (w := w) (srcSplitR V W hs) hX hZ
        (w, pull (AuxiliaryProgram.firstEmbedding hs) ((reindexEquiv (numbering c lam n)).symm y))
        (yb := toBits ((reindexEquiv (numbering c lam n)).symm y))
        (ypb := toBits ((reindexEquiv (numbering c lam n)).symm 0)) (length_toBits_symm _)
        (length_toBits_symm _) (srcSplitR_eq W hs V _ (by simp) _) (lenOf_le W RW V hlen _ _) i hyp
    refine ⟨isXBit_canonical_aux W RW _ he hs w' _ z _ ?_,
      fun hi => isZBit_canonical_aux W RW _ he hs w' _ z _ ?_⟩
    · change IsXBit (Honest.parsedReadOp
        (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
        (family W hs) (decider W hs) (reindexed W RW hs) w (family_supported W hs w)) _
      refine isXBit_parsedReadOp_fst (family W hs) (decider W hs) (reindexed W RW hs) w
        (family_supported W hs w) _ (fun yα => (enc (registerBits c lam n) ((2 ^ n) ^ lam)
          (srcSplitR V W hs) (P := QLD.Ty) (.inr (.read, w))
          (tripleBits (toBits ((reindexEquiv (numbering c lam n)).symm yα.1))
            (toBits ((reindexEquiv (numbering c lam n)).symm 0)) yα.2.1)).getD i false)
        (fun y yp α => ?_) fun y => ?_
      · dsimp only [Function.comp, fbit]
        rw [encodeAnswer_read hc]
        exact hF y yp α
      · rw [reindexed_M]
        exact (key y).1
    · change IsZBit (Honest.parsedReadOp
        (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
        (family W hs) (decider W hs) (reindexed W RW hs) w (family_supported W hs w)) _
      refine isZBit_parsedReadOp_fst (family W hs) (decider W hs) (reindexed W RW hs) w
        (family_supported W hs w) _ (fun yα => (enc (registerBits c lam n) ((2 ^ n) ^ lam)
          (srcSplitR V W hs) (P := QLD.Ty) (.inr (.read, w))
          (tripleBits (toBits ((reindexEquiv (numbering c lam n)).symm yα.1))
            (toBits ((reindexEquiv (numbering c lam n)).symm 0)) yα.2.1)).getD i false)
        (fun y yp α => ?_) fun y => ?_
      · dsimp only [Function.comp, fbit]
        rw [encodeAnswer_read hc]
        exact hF y yp α
      · rw [reindexed_M]
        exact (key y).2 hi

/-- **The bits at a Hide label.** -/
theorem bits_hide (w' : Bool) (k : Fin 7) (w : Bool)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (i : ℕ) :
    IsXBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.hide k, w), z)))
      (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.hide k, w)) i) ∧
    (i < registerBits c lam n →
      IsZBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.hide k, w), z)))
        (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.hide k, w)) i)) := by
  have hZb : i < registerBits c lam n →
      IsZBit ((canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.hide k, w), z)))
        (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.hide k, w)) i) := fun hi => by
    refine isZBit_canonical_aux W RW _ he hs w' _ z _ ?_
    change IsZBit (Honest.parsedHideOp
        (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
      (family W hs) (decider W hs) (reindexed W RW hs) w k.val (family_supported W hs w)) _
    refine isZBit_parsedHideOp_fst (family W hs) (decider W hs) (reindexed W RW hs) w k.val
      (family_supported W hs w) _
      (fun y => (toBits ((reindexEquiv (numbering c lam n)).symm y)).getD i false)
      fun y yp x => ?_
    dsimp only [Function.comp, fbit]
    rw [encodeAnswer_hide hc, getD_enc_hide (length_toBits_symm _) (length_toBits_symm _),
      if_pos hi]
  refine ⟨?_, hZb⟩
  by_cases h1 : i < registerBits c lam n
  · exact (hZb h1).isXBit
  refine isXBit_canonical_aux W RW _ he hs w' _ z _ ?_
  change IsXBit (Honest.parsedHideOp
      (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
    (family W hs) (decider W hs) (reindexed W RW hs) w k.val (family_supported W hs w)) _
  by_cases h2 : i - registerBits c lam n < registerBits c lam n
  · refine isXBit_parsedHideOp_lin (family W hs) (decider W hs) (reindexed W RW hs) w k.val
      (family_supported W hs w) _ (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2)
        (numbering c lam n ⟨_, h2⟩)) 0 fun y yp x => ?_
    dsimp only [Function.comp, fbit]
    rw [encodeAnswer_hide hc, getD_enc_hide (length_toBits_symm _) (length_toBits_symm _),
      if_neg h1, if_pos h2, toBits_symm_getD _ _ h2]
    simp
    try exact decide_eq_decide.mpr Iff.rfl
  · by_cases h3 : i - registerBits c lam n - registerBits c lam n < registerBits c lam n
    · refine isXBit_parsedHideOp_lin (family W hs) (decider W hs) (reindexed W RW hs) w k.val
        (family_supported W hs w) _ 0 (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2)
          (numbering c lam n ⟨_, h3⟩)) fun y yp x => ?_
      dsimp only [Function.comp, fbit]
      rw [encodeAnswer_hide hc, getD_enc_hide (length_toBits_symm _) (length_toBits_symm _),
        if_neg h1, if_neg h2, toBits_symm_getD _ _ h3]
      simp
      try exact decide_eq_decide.mpr Iff.rfl
    · refine isXBit_parsedHideOp_lin (family W hs) (decider W hs) (reindexed W RW hs) w k.val
        (family_supported W hs w) _ 0 0 fun y yp x => ?_
      dsimp only [Function.comp, fbit]
      rw [encodeAnswer_hide hc, getD_enc_hide (length_toBits_symm _) (length_toBits_symm _),
        if_neg h1, if_neg h2, toBits_getD,
        dif_neg (show ¬(_ < 2 ^ registerPower c lam n * fieldBits c lam n) from h3)]
      simp
      try exact decide_eq_decide.mpr Iff.rfl

end Labels

end MIPRE.Tailored.Intro.HonestChain

end
end



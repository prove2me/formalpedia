-- Prove2me | solution 1 for UpperTheory.Gal.Gen.Loc.emb_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:55:08.739897+00:00
-- url     : https://prove2.me/submissions/fc71ac46-326a-4b4d-b394-b74d134316fe

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_9b.hex_00.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormDetLe
import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_LocRho
import Theorems.hex_e1.hex_e7.Thm_UpperTheory_Gal_Gen_Loc_mk_emb_inl
import Theorems.hex_48.hex_1e.Thm_UpperTheory_Gal_Gen_Loc_mk_emb_inr
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory.Gal.Gen
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen UpperTheory.Gal.Gen.Loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace UpperTheory.Gal.Gen.Loc
theorem _root_.solution : Function.Injective (emb (E := E)) := by
  rintro (v | v) (w | w) h
  · have := congrArg InfinitePlace.mk h
    rw [mk_emb_inl, mk_emb_inl] at this
    rw [this]
  · exfalso
    have := congrArg InfinitePlace.mk h
    rw [mk_emb_inl, mk_emb_inr] at this
    subst this
    exact conjugate_ne v.embedding h.symm
  · exfalso
    have := congrArg InfinitePlace.mk h
    rw [mk_emb_inr, mk_emb_inl] at this
    subst this
    exact conjugate_ne v.embedding h
  · have := congrArg InfinitePlace.mk h
    rw [mk_emb_inr, mk_emb_inr] at this
    rw [this]
end UpperTheory.Gal.Gen.Loc

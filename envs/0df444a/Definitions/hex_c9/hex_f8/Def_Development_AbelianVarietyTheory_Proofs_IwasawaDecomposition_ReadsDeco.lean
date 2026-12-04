-- Prove2me | Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:23:12.803101+00:00
-- url     : https://prove2.me/theorems/c9f83b9c-8801-595b-bb13-c76f1971cdbb
-- title:
--   Reads Deco
-- statement:
--   Definitions and structural lemmas for Reads Deco, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReadsDeco.lean

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_6e.hex_94.Def_Formalism_LocalToGlobal_Columns_RowFormsAdelic
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.R3.RowAd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (X : Stages)
theorem rank_X' : X.toD7.sp.X'.rank = X.B.R.N X.B.R.m - 1 := by
  rw [X.toD7.sp.X'_rank, Formalism.L2.Col.rank_X'_eq]
  rfl
def ptE (h : Bridge.Gf X.toD7.sp.X') :
    GL (Fin (X.B.R.N X.B.R.m - 1)) (X.B.fields.E ⊗[X.B.fields.F] Formalism.L2.Herm.Af X.B.fields.F) :=
  Units.map (Matrix.reindexAlgEquiv (Formalism.IndefR.Lev.EAf X.toD7) (Formalism.IndefR.Lev.EAf X.toD7) (finCongr (rank_X' X))).toMonoidHom
    (Formalism.UG.bc (Formalism.IndefR.Lev.swapAE X.toD7) h.1)
variable {px : PreX X.B.toPre} (I : ColIn X.B px) (hX : X.B.fields.Ok) {U : Set I.ι}
def decoAd (t : TupU I U) (h : Bridge.Gf X.toD7.sp.X') : (Formalism.L2.Col.mtildeKGSD X.B.wts I.Ch I.sel t.1).D :=
  Formalism.L2.Col.decoOf (F := X.B.fields.F) (E := X.B.fields.E) ∅ (Formalism.L2.Col.rowSG (X.B.primes px) I.sel t.1) (ptE X h)
def ReadsDeco (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px) (cX : CoefA X.toD7.sp.X') {J : Subgroup (Bridge.Gf X.toD7.sp.X')}
    {χ : J →* ℂˣ} (t : TupU I U)
    (P : Bridge.ClassPres (Bridge.ratF X.toD7.sp.X') ((famR X I hX U Xg tr).A.MtildeCSD t) X.toD7.what₂.embLL cX.coef.ρ J χ) : Prop :=
  ∃ m : ((famR X I hX U Xg tr).A.MtildeCSD t).V →ₛₗ[X.toD7.what₂.embLL] cX.W,
    ∀ (f : ((famR X I hX U Xg tr).A.MtildeCSD t).Forms) (h : Bridge.Gf X.toD7.sp.X'),
      P.ext (f : _ → _) h = m ((((Formalism.L2.Col.mtildeKGSD X.B.wts I.Ch I.sel t.1).res (Formalism.L2.Col.mtildeKOk _ _ _ _ hX)).symm f).1
        (decoAd X I t h))
end GlobalTheory.Mem.R3.RowAd



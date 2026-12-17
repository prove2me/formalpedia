-- Prove2me | Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:28:29.780863+00:00
-- url     : https://prove2.me/theorems/668d855e-29c2-5173-80ed-820bdb6013ef
-- title:
--   Root Sub
-- statement:
--   Definitions and structural lemmas for Root Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSub.lean

import Mathlib
import Definitions.hex_8d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelDR
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RelabDR
variable {D : D7} (O : Setup D)
def rootSg (x : DV.Rt D.what₂.Tau O.N) : ℤ := if (x.2 : ℕ) < O.j then 1 else -1
abbrev rootL (x : DV.Rt D.what₂.Tau O.N) : Letter O.S.Dw := GlobalTheory.ShFam.Pad.LieGen.rootLetter O.S x
def wholeL (k : Fin (D.R.f * O.N)) : Letter O.S.Dw :=
  (letters O.S.Dw).get (Fin.cast (GlobalTheory.ShFam.Pad.length_letters O.S).symm k)
def ix : GlobalTheory.EigWhole.Var O → Letter O.S.Dw ⊕ Letter O.S.Dw
  | .inl x => .inl (rootL O x)
  | .inr (.inl k) => .inr (wholeL O k)
  | .inr (.inr k) => .inr (wholeL O (Fin.rev k))
def sg : GlobalTheory.EigWhole.Var O → ℤ
  | .inl x => rootSg O x
  | .inr (.inl _) => 1
  | .inr (.inr _) => -1
def rootSub (x : DV.Rt D.what₂.Tau O.N) : MvPolynomial (Letter O.S.Dw) ℝ := C (rootSg O x : ℝ) * X (rootL O x)
end GlobalTheory.RelabDR
end



-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.lastCoordinateUniformizerVector_spans_orthogonal_line
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:38:06.531482+00:00
-- url     : https://prove2.me/submissions/490a05de-1fb9-44df-8a8b-cc63a37d59d9

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_d1.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_LastCoordinateUniformizerVectorSpansOrthogonalLi
import Theorems.hex_ec.hex_17.Thm_Formalism_L2_Herm_hT_crd
import Theorems.hex_0a.hex_28.Thm_GlobalTheory_Mem_Col2_TilX_lastCoordinateUniformizerVector_eq_single
import Theorems.hex_75.hex_48.Thm_GlobalTheory_Mem_Col2_TilX_line_of_orth
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.BasicNotions
open NumberField
end Formalism.BasicNotions
end
end
section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
end Formalism.L2.Col
end
end
section
noncomputable section
namespace Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable (D : D7)
end Formalism.L2.Forms
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TilX
theorem hT_co {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (S : HSpace E) {n : ℕ} (h : S.rank = n) (x y : S.V) :
    S.hT x y = hform (hc.sig : E →+* E) (S.gram.reindex (finCongr h) (finCongr h)) (Crd.co S h x) (Crd.co S h y) := by
  subst h
  refine (Formalism.L2.Herm.hT_crd hc S x y).trans ?_
  have e1 : S.gram.reindex (finCongr (rfl : S.rank = S.rank)) (finCongr rfl) = S.gram := by
    ext a b
    simp
  have e2 : ∀ v, Crd.co S rfl v = Formalism.L2.Herm.crd S v := fun v => by
    funext a
    simp [Crd.co, Formalism.L2.Herm.crd, LinearEquiv.funCongrLeft]
  rw [e1, e2, e2]
end GlobalTheory.Mem.Col2.TilX
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l))
theorem solution (hg : gramN (I.rec7 l Z) B.R.m le_rfl = 1)
    (hiX : ∀ x j, iXc (I.rec7 l Z) x j = if h : j.1 < B.R.N B.R.m - 1 then x ⟨j.1, h⟩ else 0) (u : B.Word) :
    ∃ a : (I.rec7 l Z).host.E, z0v B X u = a • zc (I.rec7 l Z) := by
  rw [lastCoordinateUniformizerVector_eq_single]
  refine line_of_orth (N_m_succ B.R) (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) ?_ (iXc (I.rec7 l Z)) hiX ?_ _
  · intro h0
    letI := (I.rec7 l Z).host.cmStar
    have h1 : (I.rec7 l Z).sp.z = 0 := (Crd.co ((I.rec7 l Z).sp.X (I.rec7 l Z).R.m) (rankN (I.rec7 l Z) _ le_rfl)).map_eq_zero_iff.1 h0
    exact (I.rec7 l Z).sp.z_anis (by rw [h1]; simp)
  · intro x
    letI := (I.rec7 l Z).host.cmStar
    have h1 := (I.rec7 l Z).sp.z_orth ((Crd.co (I.rec7 l Z).sp.X' (rankP (I.rec7 l Z))).symm x)
    rw [hT_co (I.rec7 l Z).sp.cm ((I.rec7 l Z).sp.X (I.rec7 l Z).R.m) (rankN (I.rec7 l Z) _ le_rfl)] at h1
    have h2 : hform (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) (gramN (I.rec7 l Z) B.R.m le_rfl) (iXc (I.rec7 l Z) x) (zc (I.rec7 l Z)) = 0 := h1
    rw [hg] at h2
    exact h2

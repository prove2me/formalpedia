-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IwArch.exists_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:05:30.30153+00:00
-- url     : https://prove2.me/submissions/27f1dbc9-8b48-465b-bdd5-a656518f742d

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Theorems.hex_4d.hex_a4.Thm_GlobalTheory_Core_Rk_IwArch_conj_mem_UJ
import Theorems.hex_b6.hex_7d.Thm_GlobalTheory_Core_Rk_IwArch_cT_inv_cancel
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Matrix Formalism.UG GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwArch
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Core.Rk.IwArch
theorem _root_.solution (σ : A →+* A) (e : n ⊕ n ≃ ι) {Q : Matrix ι ι A} (C : GL ι A)
    (hC : cT σ C.1 * Q * C.1 = dblGram e (1 : Matrix n n A)) (hCd : C ∈ stabGL (diagSub A e))
    (hcore : ∀ G ∈ UJ σ (dblGram e (1 : Matrix n n A)),
      ∃ K ∈ UJ σ (dblGram e (1 : Matrix n n A)), K ∈ UJ σ (1 : Matrix ι ι A) ∧ G * K⁻¹ ∈ stabGL (diagSub A e))
    (g : GL ι A) (hg : g ∈ UJ σ Q) :
    ∃ k ∈ UJ σ Q, C⁻¹ * k * C ∈ UJ σ (1 : Matrix ι ι A) ∧ g * k⁻¹ ∈ stabGL (diagSub A e) := by
  obtain ⟨K, hK, hK1, hp⟩ := hcore (C⁻¹ * g * C) (hC ▸ conj_mem_UJ σ C hg)
  refine ⟨C * K * C⁻¹, ?_, ?_, ?_⟩
  · have := conj_mem_UJ σ C⁻¹ hK
    rw [← hC, cT_inv_cancel, inv_inv] at this
    exact this
  · convert hK1 using 1
    group
  · have := mul_mem (mul_mem hCd hp) (inv_mem hCd)
    convert this using 1
    group
end GlobalTheory.Core.Rk.IwArch

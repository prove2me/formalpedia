-- Prove2me | solution 1 for GlobalTheory.Mem.Top.CharAll.use
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:13:48.753461+00:00
-- url     : https://prove2.me/submissions/c0c91449-d440-4f06-bfb5-cf6528317b6d

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_6a.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EtaJUntw
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_Mem_Top_restrictedFace_eigenvalueMainTerm
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_Mem_Top_nonzeroIndexPlaces_iff
import Theorems.hex_78.hex_ba.Thm_GlobalTheory_Mem_Top_partAt_use
import Theorems.hex_87.hex_44.Thm_Formalism_DivisionValues_ValuationRepresentative_gramR_eq
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.Mem NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {F : Face D A}
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Top
namespace CharAll
theorem _root_.solution (h : CharAll R F) : (useReal R).Char (useFace R F) where
  lev :=
    { mu0 := h.lev.mu0, eta := h.lev.eta, xi := fun t => h.lev.xi t.1
      xi_inj := fun _ _ e => Subtype.ext (h.lev.xi_inj e)
      xi_base := h.lev.xi_base, xi_fin := fun t => h.lev.xi_fin t.1, xi_triv := fun t => h.lev.xi_triv t.1
      xi_tame := fun t => h.lev.xi_tame t.1, Pg := h.lev.Pg, Q_pl := fun t => h.lev.Q_pl t.1, Q_off := fun t => h.lev.Q_off t.1
      Q_de := fun p hp => (h.lev.Q_de p hp).imp fun _ h' t => h' t.1
      Q_ram := fun t => h.lev.Q_ram t.1, chi := h.lev.chi, xiR := fun t => h.lev.xiR t.1
      βY := h.lev.βY, βX := h.lev.βX, βV := h.lev.βV, βW := h.lev.βW }
  grp := ⟨fun t => h.grp.red_R t.1, fun i t => h.grp.red_L i t.1, h.grp.levels, h.grp.record, h.grp.chiW⟩
  fam :=
    { tie := by
        obtain ⟨g, c, c', H⟩ := h.fam.tie
        exact ⟨g, c, c', H.ranks, H.v0, H.tauL_ok, H.pl_inj, H.q, H.S_fin, fun t => H.ok t.1, H.gramR_eq, H.mapR, H.mapL,
          fun t => H.coefR t.1, fun i t => H.coefL i t.1⟩
      Sb := h.fam.Sb, roots := fun t => h.fam.roots t.1, pl_onto := h.fam.pl_onto, degR := fun t => h.fam.degR t.1
      degL := fun i t => h.fam.degL i t.1, muVal := fun i t => h.fam.muVal i t.1, etaVal := h.fam.etaVal }
  models :=
    { inf := h.models.inf, vpos := h.models.vpos, cX := h.models.cX, cV := h.models.cV, prX := h.models.prX
      HX := fun t => h.models.HX t.1, HV := fun i t => h.models.HV i t.1, HE := h.models.HE, HW := h.models.HW
      gE := h.models.gE, gW := h.models.gW, jX := fun t => h.models.jX t.1, jV := fun i t => h.models.jV i t.1
      νY := fun t => h.models.νY t.1, νY' := fun t => h.models.νY' t.1, ν0 := h.models.ν0, νX := fun t => h.models.νX t.1
      νV := fun i t => h.models.νV i t.1, νW := h.models.νW, BV := h.models.BV, order := h.models.order }
  chain :=
    { ωY := fun t => h.chain.ωY t.1, ωX := fun t => h.chain.ωX t.1, vY := fun t => h.chain.vY t.1, vX := fun t => h.chain.vX t.1
      ptY := fun t => h.chain.ptY t.1, ptX := fun t => h.chain.ptX t.1, ItY := fun t => h.chain.ItY t.1
      ItX := fun t => h.chain.ItX t.1, ioY := fun t => h.chain.ioY t.1, ioX := fun t => h.chain.ioX t.1
      Th := fun t => h.chain.Th t.1 }
  thP :=
    { ωP := fun i t => h.thP.ωP i t.1, vP := fun i t => h.thP.vP i t.1, pt_theta := fun i t => h.thP.pt_theta i t.1
      ioP := fun i t => h.thP.ioP i t.1, thF_mem := fun i t => h.thP.thF_mem i t.1, thF := fun i t => h.thP.thF i t.1
      thG := fun i t => h.thP.thG i t.1 }
  scal :=
    { lam0 := fun i t => h.scal.lam0 i t.1, kap := h.kap_use
      lam_off := fun b => by
        cases b
        · exact h.scal.lam_off false
        · exact h.scal.lam_off true
      zero_part_eigenvalue_abs := fun i t p hp => (h.scal.zero_part_eigenvalue_abs i t.1 p hp).trans (congrArg (fun l => Real.exp (l i)) restrictedFace_eigenvalueMainTerm.symm)
      lam_abs := fun i p v hv hp => (h.scal.lam_abs i p v hv fun b hb => hp b ((partAt_use (R := R) (F := F) b i p v).2 hb)).trans (congrArg (fun l => Real.exp (l i)) restrictedFace_eigenvalueMainTerm.symm)
      lam_tup := fun i t => h.scal.lam_tup i t.1 }
  tup :=
    { tw := fun w hw => h.tup.tw w ((nonzeroIndexPlaces_iff w).1 hw)
      mu_off := fun w hw => Subtype.ext (h.tup.mu_off w hw)
      mu_used := fun t => t.2.imp Subtype.ext fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩
      mu_ne := fun w hw e => h.tup.mu_ne w hw (congrArg Subtype.val e)
      mu_conj := fun w => Subtype.ext (h.tup.mu_conj w)
      mu_on := h.tup.mu_on }
end CharAll
end GlobalTheory.Mem.Top

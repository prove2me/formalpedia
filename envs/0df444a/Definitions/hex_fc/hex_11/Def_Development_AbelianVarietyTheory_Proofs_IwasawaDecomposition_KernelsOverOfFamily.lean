-- Prove2me | Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:49.741075+00:00
-- url     : https://prove2.me/theorems/fc112501-f01a-5c53-9882-4b020c3be532
-- title:
--   Kernels Over Of Family
-- statement:
--   Definitions and structural lemmas for Kernels Over Of Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelsOverOfFamily.lean

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChThOkOfColIn
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CharValCompare_T_mem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_97.hex_0b.Thm_GlobalTheory_GalTheta_Period_period
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_KerT_Hyp_g_mem
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_MemLoc_KerAll_step
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_TopStep_tilOk_of_avoid
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
namespace GlobalTheory.Mem.Col2.KerRat
section General
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  (A : Amb X) {G : ChGlob X R.m} {m2 : ℕ} (u : Pr.Word)
variable {u} {r : Reps sel mu cst L u (topLev Ch sel mu cst (rPsymF Ch))} {rho : ∀ i, (r.step i).Cl → ℂ}
  {rho' : ∀ i, (r.step (i + 1)).Cl → ℂ}
  {jet : ∀ i, (r.step i).Cl → (r.step (i + 1)).Cl → (Pol ℂ X.Tau (R.N i) →ₗ[ℂ] Pol ℂ X.Tau (R.N (i + 1)))} {DG : ℕ}
end General
section True
open GlobalTheory.Mem GlobalTheory.Mem.Chr Formalism.MainNotions
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)
def reps (u : B.Word) (a : I.ι) : Reps (Pr := B.primes X) I.sel (I.tup a) (I.cst a) (I.idx a) u (I.Tp a) :=
  ⟨fun j => (I.stp u a j).rp, fun j => (I.stp u a j).rp_spec⟩
abbrev kTrue (u : B.Word) (a : I.ι) : PtKer (I.chIn u a) (B.hcW u) :=
  fun i => kAt (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u i
abbrev thTrue (u : B.Word) (a : I.ι) (m2 : ℕ) : ChTh (Pr := B.primes X) B.wts I.sel (I.tup a) u m2 :=
  chTh (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) I.A u m2
abbrev evT (B : GlobalTheory.Mem.Base) (u : B.Word) (i : ℕ) :
    VV B.fields.K (lamT (B.hcW u) i) →ₛₗ[B.embLL] (Fr B.fields.emb B.embLL (B.R.N i) → ℂ) :=
  evV B.fields.emb 1 (lamT (B.hcW u) i) B.embLL
variable {I}
variable (I) (l : I.Laws)
def colForm (h : I.Ok) (u : B.Word) (a : I.ι) (φ : MfV (Pr := B.primes X) B.wts I.Ch u) : ((I.fm l u a).lat 0).V :=
  ⟨fun c => φ.1 ((I.stp u a 0).rep c).1.1.deco, fun c g =>
    (StepZero.form_smul ((I.Tp a).pref u 0) (lamT (B.hcW u) 0) (StepZero.levGAt_zero (I.Tp a) (h.idx_ok a))
      (StepZero.levQAt_zero (I.Tp a) (h.idx_ok a)) φ c.1 g.1 _).symm.trans (congrArg (fun q => φ.1 q.1.1.deco) g.2)⟩
theorem tilOk (h : I.Ok) (u : B.Word) (a : I.ι) : TilOk (B.primes X) I.sel (I.tup a) u :=
  tilOk_of_avoid (base_fields_primes_ok B X).2.1 h.sel_ok u ⟨h.T_mem u, h.g_mem⟩
def rowForm (h : I.Ok) (u : B.Word) (a : I.ι) (z : MtildeV (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps) : (I.per l u a).Mt :=
  PeriodOnStep.rowEmb (Pr := B.primes X) (I := I.chIn u a) B.wts I.Ch I.sel (I.tup a) I.Ps (I.perIn u a).b0 (I.perIn u a).til
    (I.perIn u a).ext (I.perIn u a).tz (I.perIn u a).H (tilOk I h u a).2.2 B.embLL z
structure KernelsOver (h : I.Ok) (u : B.Word) (a : I.ι) : Prop where

  mat : ∀ i (hi : i + 2 < B.R.m) c c' x, (I.chain l u a).Kmap i c c' (evT B u i x) = evT B u (i + 1)
    (matK (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) (thTrue I u a (B.R.m - 2)) i (Idx.get c.1 (by omega))
      (Idx.get c'.1 (by omega)) ((I.stp u a i).rep c).1.1 ((I.stp u a (i + 1)).rep c').1.1 x)

  cp1 : ∀ c c' x, (I.chain l u a).Kmap (B.R.m - 2) c c' (evT B u _ x) = evT B u _
    (cp1K (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) (thTrue I u a (B.R.m - 2))
      (Idx.get c.1 (by have := h.hm; omega)) ((I.stp u a _).rep c).1.1 ((I.stp u a _).rep c').1.1 ((I.stp u a _).rep c').1.2 x)

  top : ∀ c c' x q, HEq ((I.stp u a (B.R.m - 2 + 1 + 1)).rep c').1.1 q → ∃ y,
    (I.chain l u a).Kmap (B.R.m - 2 + 1) c c' (evT B u _ x) = evT B u _ y ∧
      HEq y (topDegreeKTwo (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (thTrue I u a (B.R.m - 2))
        ((I.stp u a _).rep c).1.1 ((I.stp u a _).rep c).1.2 q x)

  cp2 : ∀ c c' x d, ((I.stp u a (B.R.m - 2 + 1 + 1)).rep c').1.1 = tilAt I.sel (I.tup a) u h.hm.symm d → ∃ y,
    (I.chain l u a).Kmap (B.R.m - 2 + 1) c c' (evT B u _ x) = evT B u _ y ∧
      HEq y (cp2K (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (thTrue I u a (B.R.m - 2))
        ((I.stp u a _).rep c).1.1 ((I.stp u a _).rep c).1.2 (toRow I.sel (I.tup a) d) x)

  krat : ∀ i, i < B.R.m → (I.fm l u a).KRat i

  prat : (I.fm l u a).PRat

  period : Nonempty ((I.idx a).β (B.R.m - 2 + 1)) ∧ ∀ b : (I.idx a).β (B.R.m - 2 + 1),
    ∃ (hY : YbHyp (Pr := B.primes X) (R := B.R) I.sel (I.tup a) (I.cst a) (I.idx a) u (B.R.m - 2) b)
      (hK : KerEquivC (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u (B.R.m - 2) b hY I.Ps)
      (hF : ∀ j, (chF (Pr := B.primes X) B.wts I.sel (I.tup a) (I.idx a) u j).Ok)
      (hM : (mtildeGSD (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps).Ok), ∀ φ z,
        (I.per l u a).PtilCol ((I.fm l u a).emb 0 (colForm I l h u a φ)) (rowForm I l h u a z) =
          B.embLL (PtilFF (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps hM u
            (colMu (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u (B.R.m - 2) b hY I.Ps hK hF
              (h.idx_ok a) φ).1 z.1)
section Parts
variable {I} {u : B.Word} {a : I.ι}
end Parts
variable (Z : TC.Later B (I.cols l))
abbrev ThHypAt (u : B.Word) (a : I.ι) : Prop :=
  ThHypN (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) I.glob (seamOf B (I.cols l) Z.W Z.V Z.S Z.N Z.G)
    (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi I.J.cD u (B.R.m - 2)
abbrev FamilyLaws : Prop :=
  (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G).EqP I.chi ∧ (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G).VecP I.chi
end True
end GlobalTheory.Mem.Col2.KerRat



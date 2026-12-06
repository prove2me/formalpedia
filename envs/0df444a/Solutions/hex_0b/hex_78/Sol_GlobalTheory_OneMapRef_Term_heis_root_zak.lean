-- Prove2me | solution 1 for GlobalTheory.OneMapRef.Term.heis_root_zak
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:59:56.124616+00:00
-- url     : https://prove2.me/submissions/d64dc005-4191-408a-aa0d-220de9f6a385

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_b5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignExists
import Definitions.hex_32.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjectionStatement
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormPeriodRelation
import Definitions.hex_a7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicThetaOfTestFunctionExistsLawsFockVectorsStatement
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_c0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionFixesLevelVectorUpToUnit
import Definitions.hex_98.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HostElementIdempotentModTwo
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignIndependent
import Theorems.hex_f3.hex_4e.Thm_GlobalTheory_ClsVal_Const_isSB_smul_tf
import Theorems.hex_8a.hex_2a.Thm_GlobalTheory_Ker_SignVac_isLatVac_iff
import Theorems.hex_bc.hex_a8.Thm_GlobalTheory_Ker_epsW_neg_rows
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_OneMapRef_Flip_exists_flip_model
import Theorems.hex_1a.hex_c3.Thm_GlobalTheory_OneMapRef_Term_heisG_smul
import Theorems.hex_1b.hex_7c.Thm_GlobalTheory_OneMapRef_Term_heis_root
import Theorems.hex_28.hex_d3.Thm_GlobalTheory_OneMapRef_Term_isMov_fmt_one
import Theorems.hex_99.hex_22.Thm_GlobalTheory_OneMapRef_Term_isRoots_neg
import Theorems.hex_40.hex_ff.Thm_GlobalTheory_OneMapRef_Term_markAd_zsmul
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_67.hex_bd.Thm_GlobalTheory_T_adelicTheta_of_testFunction_exists_laws_fockVectors
import Theorems.hex_b9.hex_a9.Thm_GlobalTheory_TensLatMove_hatA_move
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Term
open GlobalTheory.Ker GlobalTheory.TensLatMove
variable {D : D7} {S T : HSp D}
theorem solution {r g : ℕ} (hr : T.rank = r) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {X : Data D.host.E r}
    {eT : D.what₂.Tau ≃ X.Ψ} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r}
    (hS : IsSet ψ θ S T hr X eT bas) {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hom : IsWeak ψ S T om)
    {w : D.host.E} (hw : IsIntegral ℤ w) (hw' : w + cc w = 1) (hw2 : IdemTwo w) {Z : Fam T} (hZ : IsONeg T X.p0 Z)
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
    {h : GA D S} {g' : GA D T} {Λ : Lt D.host.E S.rank} (hΛ : Λ ∈ Vset D.host.E S.rank 1)
    (hmv : IsMov (fmtC S h) (stdL D.host.E S.rank) Λ) {L : Lt D.host.E r} (hL : SelfD X L) (hLG : latW hr L = latG T g')
    {v : TF S.rank g} (hv : IsVac X bas w (tens (stdL D.host.E S.rank) L) v) {a : ℂ} {f : WO S T → ℂ}
    (hf : Zak ψ θ hr eT bas idx (frOf hr eT Z) (a • v) f) {ι mk : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E)}
    (hι : LatEmb T (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι)) (hmk : ∀ a, mk a ∈ L)
    (hm : MarkAd hr l (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι) g' mk) {N k B : ℕ} (hN : l.M ∣ N)
    (hN' : Ideal.span {(N : 𝓞 D.host.E)} • stdL D.host.E S.rank ≤ Λ) (hk : Nat.Coprime k l.M)
    (hk' : Ideal.span {(k : 𝓞 D.host.E)} • stdL D.host.E S.rank ≤ Λ) (hB : B ≠ 0) {e : Formalism.L2.Theta.AE D}
    {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) (hP : ∀ PP ∈ P, (B : 𝓞 D.host.E) ∉ PP.asIdeal) (hs : SuppAt e S h)
    {ε : ℤ} {Y₀ Y : (Fin S.rank → LevQ Dw l) → Matrix (Fin S.rank) (Fin r) D.host.E}
    (hY₀ : IsRoots l (LinearMap.range ι) (ε • ι) l.M Y₀) (hY : IsRoots l L (ε • mk) N Y) {q : Fin S.rank → LevQ Dw l}
    (hq : ∀ b, (B : 𝓞 D.host.E) • q b = 0) :
    heisO ψ S T (actO S T h g' (finR S hr (-Y₀ q))) (om (h, 1) f) = heisO ψ S T (finR S hr (-Y q)) (om (h, 1) f) := by
  subst hr
  obtain rfl : L = latG T g' := hLG
  replace hm : MarkAd (T := T) rfl l ι g' mk := hm
  have hι' : LinearMap.range ι = latG T 1 := hι.2
  rw [hι'] at hY₀
  obtain ⟨X', m, hq', bas', idx', hsy, π, -, hEF, -⟩ := Flip.exists_flip_model D S T _ g rfl ψ θ X eT bas idx hS
    (T.rank - X.p0) (Nat.add_sub_cancel' X.p0_le)
  replace hEF : ∀ u v, EF X' u v = EF X u v := hEF
  have hL' : SelfD X' (latG T g') := ⟨hL.1, by simpa only [hEF] using hL.2⟩
  let C := ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hsy
  have hz := (GlobalTheory.T.adelicTheta_of_testFunction_exists_laws_fockVectors D S T _ g rfl ψ θ X eT bas idx hS Z hZ).1
  have hsb := Const.isSB_smul_tf a hv.1
  have hlat : IsLatVac (heisO ψ S T) (hatA S T (tens (stdL D.host.E S.rank) (latG T g'))) f := by
    refine (SignVac.isLatVac_iff D S T C w hw hw' hw2 1 _ (Base.stdL_mem_Vset _ 1) _ hL' f hf.1).2 fun y hy => ?_
    obtain ⟨u1, -, -, -, u5, -⟩ := (hz _ hsb).2 f hf
    have hsb' := ((heisG_laws _ _ X g bas idx S.rank hS.2.2.2.2.2.2.2 hS.2.2.2.1).2.2.2 (-y) _ hsb).1
    have h1 := ((hz _ hsb').2 _ (u5 y)).2.2.1 (SW.epsW X w (-y))
    have h2 : SW.epsW X w (-y) • heisG X bas (-y) (a • v) = a • v := by
      rw [heisG_smul, smul_comm, hv.2.2 _ (neg_mem hy)]
    have h3 : SW.epsW C.X w y = SW.epsW X w (-y) := by
      rw [epsW_neg_rows]
      change SW.epsW X' w y = _
      simp only [SW.epsW, hEF]
    rw [h2] at h1
    rw [h3]
    exact u1 _ h1
  have hlat' := (hatA_move D S T C h 1 _ _ _ _ hmv (isMov_fmt_one _)).2 om hom f hf.1 hlat
  exact heis_root C hΛ hmv hL' hlat'.1 (fun a => neg_mem (zsmul_mem (hι' ▸ LinearMap.mem_range_self ι a) ε))
    (fun a => neg_mem (zsmul_mem (hmk a) ε)) (markAd_zsmul hm ε) hN hN' hk hk' hB he hP hs (isRoots_neg hY₀)
    (isRoots_neg hY) hq

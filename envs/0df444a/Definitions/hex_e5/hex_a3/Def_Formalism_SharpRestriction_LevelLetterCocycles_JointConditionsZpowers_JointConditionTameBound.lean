-- Prove2me | Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:54:39.819799+00:00
-- url     : https://prove2.me/theorems/e5a3d404-fabe-50af-87ec-af76a19f3bfd
-- title:
--   Joint Condition Tame Bound
-- statement:
--   Definitions and structural lemmas for Joint Condition Tame Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JointConditionTameBound.lean

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module
section Ker
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
    [TopologicalSpace LL] [IsTopologicalRing LL] [CommRing O] [Algebra O LL]
def LocLat.ofGRep (A : GRep G Qp LL O) (L : Lattice (O := O) A.ρ) : LocLat G Qp LL O :=
  { V := A.V, ρ := A.ρ, cont := A.cont, L := L }
variable (Yt : LocLat G Qp LL O) (p : Yt.V →ₗ[LL] LL) (e₀ : Yt.V) (hpe : p e₀ = 1)
theorem ker_stable (hp : ∀ g v, p (Yt.ρ g v) = p v) :
    ∀ g, ∀ u ∈ LinearMap.ker p, Yt.ρ g u ∈ LinearMap.ker p := by
  intro g u hu
  rw [LinearMap.mem_ker] at hu ⊢
  exact (hp g u).trans hu
def kerProj : Yt.V →ₗ[LL] ↥(LinearMap.ker p) :=
  LinearMap.codRestrict _ (LinearMap.id - (LinearMap.toSpanSingleton LL Yt.V e₀) ∘ₗ p) (by
    intro v
    rw [LinearMap.mem_ker]
    simp [hpe])
theorem kerProj_coe (v : Yt.V) : ((kerProj Yt p e₀ hpe v : ↥(LinearMap.ker p)) : Yt.V) = v - p v • e₀ := rfl
theorem kerProj_of_mem (u : ↥(LinearMap.ker p)) : kerProj Yt p e₀ hpe (u : Yt.V) = u := by
  apply Subtype.ext
  rw [kerProj_coe, LinearMap.mem_ker.mp u.2, zero_smul, sub_zero]
def kerT : Submodule O ↥(LinearMap.ker p) :=
  Yt.L.T.comap ((LinearMap.ker p).subtype.restrictScalars O)
theorem kerT_eq_map (hint : ∀ v ∈ Yt.L.T, p v ∈ Set.range (algebraMap O LL)) (he₀ : e₀ ∈ Yt.L.T) :
    kerT Yt p = Yt.L.T.map ((kerProj Yt p e₀ hpe).restrictScalars O) := by
  ext u
  constructor
  · intro hu
    exact ⟨(u : Yt.V), hu, kerProj_of_mem Yt p e₀ hpe u⟩
  · rintro ⟨v, hv, rfl⟩
    show ((kerProj Yt p e₀ hpe v : ↥(LinearMap.ker p)) : Yt.V) ∈ Yt.L.T
    rw [kerProj_coe]
    obtain ⟨a, ha⟩ := hint v hv
    rw [← ha, algebraMap_smul]
    exact Yt.L.T.sub_mem hv (Yt.L.T.smul_mem a he₀)
theorem kerT_free [IsDomain O] [IsPrincipalIdealRing O] : Module.Free O ↥(kerT Yt p) := by
  have := Yt.L.free
  have : Module.Finite O ↥Yt.L.T := Module.Finite.iff_fg.mpr Yt.L.fg
  let N' : Submodule O ↥Yt.L.T := LinearMap.ker ((p.restrictScalars O) ∘ₗ Yt.L.T.subtype)
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Module.Free.chooseBasis O ↥Yt.L.T) N'
  have hN : Module.Free O ↥N' := Module.Free.of_basis b
  let eqv : ↥N' ≃ₗ[O] ↥(kerT Yt p) :=
    { toFun := fun t => ⟨⟨(t : ↥Yt.L.T), t.2⟩, (t : ↥Yt.L.T).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨⟨((u : ↥(LinearMap.ker p)) : Yt.V), u.2⟩, (u : ↥(LinearMap.ker p)).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Free.of_equiv eqv
include hpe in
theorem kerT_span (hint : ∀ v ∈ Yt.L.T, p v ∈ Set.range (algebraMap O LL)) (he₀ : e₀ ∈ Yt.L.T) :
    Submodule.span LL ((kerT Yt p : Submodule O ↥(LinearMap.ker p)) : Set ↥(LinearMap.ker p)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have h1 : (u : Yt.V) ∈ Submodule.span LL (Yt.L.T : Set Yt.V) := by
    rw [Yt.L.span]
    trivial
  have h2 := Submodule.mem_map_of_mem (f := kerProj Yt p e₀ hpe) h1
  rw [kerProj_of_mem, Submodule.map_span] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, kerT_eq_map Yt p e₀ hpe hint he₀]
  exact ⟨v, hv, rfl⟩
def kerLat [IsDomain O] [IsPrincipalIdealRing O] (hp : ∀ g v, p (Yt.ρ g v) = p v)
    (hint : ∀ v ∈ Yt.L.T, p v ∈ Set.range (algebraMap O LL)) (he₀ : e₀ ∈ Yt.L.T) :
    Lattice (O := O) (subRho (GRep.ofLat Yt) (LinearMap.ker p) (ker_stable Yt p hp)) where
  T := kerT Yt p
  stable := fun g x hx => Yt.L.stable g x hx
  fg := by
    rw [kerT_eq_map Yt p e₀ hpe hint he₀]
    exact Yt.L.fg.map _
  free := kerT_free Yt p
  span := kerT_span Yt p e₀ hpe hint he₀
def kerY [IsDomain O] [IsPrincipalIdealRing O] (hp : ∀ g v, p (Yt.ρ g v) = p v)
    (hint : ∀ v ∈ Yt.L.T, p v ∈ Set.range (algebraMap O LL)) (he₀ : e₀ ∈ Yt.L.T) : LocLat G Qp LL O :=
  LocLat.ofGRep ((GRep.ofLat Yt).sub (LinearMap.ker p) (ker_stable Yt p hp)) (kerLat Yt p e₀ hpe hp hint he₀)
variable (G Qp LL O) in

def trivZ (hinj : Function.Injective (algebraMap O LL)) : LocLat G Qp LL O :=
  { V := LL
    ρ := 1
    cont := fun _ => continuous_const
    L :=
      { T := LinearMap.range (Algebra.linearMap O LL)
        stable := fun _ _ hx => hx
        fg := by
          rw [LinearMap.range_eq_map]
          exact Submodule.FG.map _ Module.Finite.fg_top
        free := Module.Free.of_equiv (LinearEquiv.ofInjective (Algebra.linearMap O LL) hinj)
        span := by
          rw [eq_top_iff]
          intro x _
          have h1 : (1 : LL) ∈ Submodule.span LL ((LinearMap.range (Algebra.linearMap O LL) : Submodule O LL) : Set LL) :=
            Submodule.subset_span ⟨1, by simp⟩
          have := Submodule.smul_mem _ x h1
          simpa using this } }
end Ker
def JointConditionTameBound (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (π : D.nd.X i) (M0 h0 cB : ℕ) : Prop :=
  D.nd.l i ≠ 2 ∧ ∀ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.E))
    (hw : w ∈ placesOver D.host.E (D.nd.l i)),
    Br.inert D.nbr i w hw = IK (D.nbr i w hw).Kw ∧ (D.nbr i w hw).Kw.1 ≤ Ks (D.nbr i w hw).Kw 1 ∧
    ∀ (C : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw) (hs : Good (D.nbr i w hw).Kw 1 C.LL)
      (Y : LocLat (Br.G D.nbr i w hw) ℚ_[D.nd.l i] ↥C.LL.1 ↥(OL C.LL)),
      IsCrys (Br.PD D.loc D.nbr i w hw) Y.ρ →
      (∀ τ, JumpsInV (Br.PD D.loc D.nbr i w hw) Y.ρ τ
        {a | IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (Formalism.MainNotions.TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i r π))) τ a}) →
      (∀ a ∈ Formalism.MainNotions.LocalSituation.Jset (Formalism.MainNotions.LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 C.LL hs) Y,
        -(M0 : ℤ) ≤ a ∧ a ≤ h0) ∧
      ∀ e < D.R.t, Formalism.MainNotions.LocalSituation.cTBY
        (Formalism.MainNotions.LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 C.LL hs) Y M0 h0 e ≤ cB
end Formalism.MainNotions.N



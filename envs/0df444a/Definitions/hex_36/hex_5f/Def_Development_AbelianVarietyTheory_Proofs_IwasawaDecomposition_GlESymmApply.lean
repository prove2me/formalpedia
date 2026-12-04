-- Prove2me | Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:46:14.962153+00:00
-- url     : https://prove2.me/theorems/365fefbf-ce43-5483-82dd-99d5839ac9c7
-- title:
--   Gl ESymm Apply
-- statement:
--   Definitions and structural lemmas for Gl ESymm Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlESymmApply.lean

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
namespace GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
section Local
@[ext] structure Pr (R V k : Type) [CommRing R] [AddCommGroup V] [Module R V] where
  L : Submodule R V
  f : V → k
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
structure Pr.Ok (res : R →+* k) (p : Pr R V k) : Prop where
  sat : ∀ s x, res s ≠ 0 → s • x ∈ p.L → x ∈ p.L
  add : ∀ x ∈ p.L, ∀ y ∈ p.L, p.f (x + y) = p.f x + p.f y
  smul : ∀ a, ∀ x ∈ p.L, p.f (a • x) = res a * p.f x
  off : ∀ x, x ∉ p.L → p.f x = 0
  ne : ∃ x, p.f x ≠ 0
def Pr.IsKer (q : Pr R V k) (Λ : Submodule R V) : Prop := ∀ y, y ∈ Λ ↔ y ∈ q.L ∧ q.f y = 0
def Pr.Inc (res : R →+* k) (t : R) (p q : Pr R V k) : Prop :=
  q.Ok res ∧ q.IsKer p.L ∧ ∃ e, q.f e = 1 ∧ p.f (t • e) = 1
def Pr.act (g : V ≃ₗ[R] V) (p : Pr R V k) : Pr R V k := ⟨p.L.map (g : V →ₗ[R] V), fun x => p.f (g.symm x)⟩
def Pr.dil (a : k) (p : Pr R V k) : Pr R V k := ⟨p.L, fun x => a * p.f x⟩
structure Red (res : R →+* k) (t : R) (Λ : Submodule R V) {W : Type} [AddCommGroup W] [Module k W] (π : V → W) : Prop where
  add : ∀ x ∈ Λ, ∀ y ∈ Λ, π (x + y) = π x + π y
  smul : ∀ a, ∀ x ∈ Λ, π (a • x) = res a • π x
  surj : ∀ w, ∃ x ∈ Λ, π x = w
  ker : ∀ x ∈ Λ, π x = 0 ↔ ∃ y ∈ Λ, ∃ s, res s ≠ 0 ∧ s • x = t • y
example : Pr.Ok (RingHom.id k) (⟨⊤, id⟩ : Pr k k k) :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => (h trivial).elim, ⟨1, one_ne_zero⟩⟩
example : Red (RingHom.id k) 0 (⊤ : Submodule k k) (id : k → k) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun w => ⟨w, trivial, rfl⟩, fun x _ =>
    ⟨fun h => ⟨0, trivial, 1, one_ne_zero, by simpa using h⟩, fun ⟨_, _, s, hs, h⟩ => by
      have h' : s * x = 0 := by simpa using h
      exact (mul_eq_zero.1 h').resolve_left hs⟩⟩
def Unram (res : R →+* k) (t : R) : Prop := res t = 0 ∧ ∀ a, res a = 0 → ∃ s b, res s ≠ 0 ∧ s * a = t * b
abbrev loc (res : R →+* k) (M : Submodule R V) : Submodule R V :=
  @Formalism.HermitianLatticesTheory.localization₂ R _ V _ _ (RingHom.ker res) (RingHom.ker_isPrime res) M
variable {W : Type} [AddCommGroup W] [Module k W]
def locExt (res : R →+* k) (M : Submodule R V) (pr : M →+ W) (x : V) : W :=
  if h : ∃ s, res s ≠ 0 ∧ s • x ∈ M then (res h.choose)⁻¹ • pr ⟨_, h.choose_spec.2⟩ else 0
def pairOf (res : R →+* k) (M : Submodule R V) (pr : M →+ W) (φ : Module.Dual k W) : Pr R V k :=
  ⟨loc res M, fun x => φ (locExt res M pr x)⟩
theorem Pr.mem_act (g : V ≃ₗ[R] V) (p : Pr R V k) (x : V) : x ∈ (p.act g).L ↔ g.symm x ∈ p.L :=
  Submodule.mem_map_equiv _
theorem Pr.Ok.act {res : R →+* k} {p : Pr R V k} (h : p.Ok res) (g : V ≃ₗ[R] V) : (p.act g).Ok res := by
  refine ⟨fun s x hs hx => ?_, fun x hx y hy => ?_, fun a x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [Pr.mem_act] at hx ⊢
    rw [map_smul] at hx; exact h.sat s _ hs hx
  · rw [Pr.mem_act] at hx hy
    show p.f _ = p.f _ + p.f _
    rw [map_add, h.add _ hx _ hy]
  · rw [Pr.mem_act] at hx
    show p.f _ = _ * p.f _
    rw [map_smul, h.smul _ _ hx]
  · rw [Pr.mem_act] at hx
    exact h.off _ hx
  · obtain ⟨x, hx⟩ := h.ne
    exact ⟨g x, by show p.f _ ≠ 0; rwa [g.symm_apply_apply]⟩
theorem Pr.Ok.dil {res : R →+* k} {p : Pr R V k} (h : p.Ok res) {a : k} (ha : a ≠ 0) : (p.dil a).Ok res := by
  refine ⟨h.sat, fun x hx y hy => ?_, fun b x hx => ?_, fun x hx => ?_, ?_⟩
  · show a * _ = a * _ + a * _
    rw [h.add _ hx _ hy, mul_add]
  · show a * _ = _ * (a * _)
    rw [h.smul _ _ hx]; ring
  · show a * _ = 0
    rw [h.off _ hx, mul_zero]
  · obtain ⟨x, hx⟩ := h.ne
    exact ⟨x, mul_ne_zero ha hx⟩
theorem Pr.Inc.act {res : R →+* k} {t : R} {p q : Pr R V k} (h : Pr.Inc res t p q) (g : V ≃ₗ[R] V) :
    Pr.Inc res t (p.act g) (q.act g) := by
  obtain ⟨h1, h2, e, h3, h4⟩ := h
  refine ⟨h1.act g, fun y => ?_, g e, ?_, ?_⟩
  · rw [Pr.mem_act, Pr.mem_act]; exact h2 _
  · show q.f _ = 1
    rwa [g.symm_apply_apply]
  · show p.f _ = 1
    rwa [← map_smul, g.symm_apply_apply]
end Local
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
def glE (γ : GL (Fin n) E) : (Fin n → E) ≃ₗ[𝓞 E] (Fin n → E) :=
  LinearEquiv.ofLinear ((Matrix.mulVecLin γ.1).restrictScalars (𝓞 E)) ((Matrix.mulVecLin (γ⁻¹).1).restrictScalars (𝓞 E))
    (LinearMap.ext fun x => by
      show γ.1 *ᵥ ((γ⁻¹).1 *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec])
    (LinearMap.ext fun x => by
      show (γ⁻¹).1 *ᵥ (γ.1 *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec])
abbrev GA (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) : Type := UPts σ J (FiniteAdeleRing (𝓞 F) F)
def AtV (v : HeightOneSpectrum (𝓞 F)) (η : GA σ J) : Prop := ∀ v', v' ≠ v → bc (prV (E := E) v') η.1 = 1
def MulsF (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F)) (hv : (T : 𝓞 F) ∈ v.asIdeal) (a : ℤ)
    (h : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Prop :=
  ∃ hg : h ∈ stabGL (latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (σ : E →+* E) J S.Lb))),
    ∀ x : latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (σ : E →+* E) J S.Lb)),
      a • S.fT v hv ⟨h.1 *ᵥ x.1, (hg x.1).1 x.2⟩ = S.fT v hv x
def PMap (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F)) (hv : (T : 𝓞 F) ∈ v.asIdeal) {k : Type} [Field k]
    (p : GA σ J → Pr (𝓞 E) (Fin n → E) k) : Prop :=
  (∀ γ ∈ UJ (σ : E →+* E) J, ∀ x x' : GA σ J, x'.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * x.1 →
    p x' = (p x).act (glE γ)) ∧
  (∀ x δ : GA σ J, p (x * δ) = p x ↔ bc (prV (E := E) v) δ.1 ∈ S.Uloc v) ∧
  ∀ (x δ : GA σ J) (a : ℤ), IsDia S v hv a δ → p (x * δ) = (p x).dil (a : k)
def valAt {k M : Type} [Zero M] (v : HeightOneSpectrum (𝓞 F)) (p : GA σ J → Pr (𝓞 E) (Fin n → E) k) (g : GA σ J → M) (x : GA σ J)
    (q : Pr (𝓞 E) (Fin n → E) k) : M :=
  if h : ∃ η, AtV v η ∧ p (x * η) = q then g (x * h.choose) else 0
def upAd {k M : Type} [Field k] [AddCommMonoid M] (res : 𝓞 E →+* k) (t : 𝓞 E) (v : HeightOneSpectrum (𝓞 F))
    (p : GA σ J → Pr (𝓞 E) (Fin n → E) k) (g : GA σ J → M) (x : GA σ J) : M :=
  ∑ᶠ q ∈ {q | Pr.Inc res t (p x) q}, valAt v p g x q
end Adelic
section Tied
variable {D : D7} {u : D.what₂.Word} {A : AtTTied u} {i : ℕ} {hi : i ≤ D.R.m}
def pc (P : LvTied u A i hi) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) :
    Pr (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E) ((D.mem u).A.Fv v) :=
  pairOf (A.res v) (Ld D u i hi c) (P.pr v c) ((D.fm u).fv i v c)
abbrev mov (K : ClsTied u i hi) (v : HeightOneSpectrum (𝓞 D.host.F)) (c : (D.mem u).C.cls i)
    (γ : GL (Fin (D.R.N i)) D.host.E) (c' : (D.mem u).C.cls i) :
    GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F) :=
  bc (prV (E := D.host.E) v) ((K.y c).1⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ * (K.y c').1)
abbrev dualV (K : ClsTied u i hi) (v : HeightOneSpectrum (𝓞 D.host.F)) :=
  latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v)
    (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) K.lev.Lb))
end Tied
end GlobalTheory.LevelHecke
end



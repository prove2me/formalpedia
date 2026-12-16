-- Prove2me | Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:16:09.055319+00:00
-- url     : https://prove2.me/theorems/3d9272df-9694-5749-a503-e784eb1001b3
-- title:
--   PStab Eq
-- statement:
--   Definitions and structural lemmas for PStab Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/PStabEq.lean

import Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_54.hex_4b.Thm_Formalism_L2_G_Cmp_LocAt_isPt_smul
import Theorems.hex_1a.hex_0a.Thm_Formalism_L2_G_Cmp_colSpan_map
import Theorems.hex_ce.hex_71.Thm_Formalism_L2_G_Cmp_mem_map_conj
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_9e.hex_4c.Thm_Formalism_L2_G_awayEx_of
import Theorems.hex_70.hex_58.Thm_Formalism_L2_G_ptOne_of
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_9b.hex_d4.Thm_Formalism_MainNotions_Pf14_colSpan_map
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem
import Theorems.hex_f1.hex_44.Thm_Formalism_UG_P_rational_points_le_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.CmpJ.PStabEq
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
def LocHypC (S : StepLevel F E σ J T f bad) (A : LocAt F E n G) : Prop :=
  ∀ v (x : GL (Fin n) (E ⊗[F] (A.pl v).1.adicCompletion F)), x ∈ S.Uloc (A.pl v).1 →
    (∀ a b, (((bc (A.phE v) A.B)⁻¹ * bc (A.ph v) x * bc (A.phE v) A.B : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) a b ∈
      (A.pl v).1.adicCompletionIntegers F) ∧
    ∀ a b, ((((bc (A.phE v) A.B)⁻¹ * bc (A.ph v) x * bc (A.phE v) A.B)⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) a b ∈
      (A.pl v).1.adicCompletionIntegers F
def GamOnto (S : StepLevel F E σ J T f bad) (A : LocAt F E n G) (i : G.comp) : Prop :=
  ∀ δ : GL (Fin n) E, δ ∈ UJ (σ : E →+* E) J →
    (∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal →
      bc (prV (E := E) w) ((A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) δ * A.yG i) ∈ S.Uloc w) →
    δ ∈ (A.gamI i).range
def StabAt (S : StepLevel F E σ J T f bad) (x : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Type :=
  {δ : GL (Fin n) E // δ ∈ UJ (σ : E →+* E) J ∧ x⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) δ * x ∈ S.U}
variable {A : LocAt F E n G} (S : StepLevel F E σ J T f bad)
variable {S}
theorem bc_mem {γ : GL (Fin n) E} (hγ : γ ∈ UJ (σ : E →+* E) J) :
    bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) :=
  Formalism.UG.P.rational_points_le_holds F E (Fin n) σ J (FiniteAdeleRing (𝓞 F) F) ⟨γ, hγ, rfl⟩
theorem U_le {y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)} (hy : y ∈ S.U) : y ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) :=
  ((S.U_eq y).1 hy).1
section Stab
variable (H : LocGood σ J A) (hW : LocInt A) (hH : LocHyp S A) (hHc : LocHypC S A) (hbad : ∀ w ∈ bad, ((p : ℕ) : 𝓞 F) ∉ w.asIdeal)
  (hA : A.ActB)
  (hΓ : ∀ i (γ : (G.lev i).Γ), (A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i ∈
        UPts σ J (FiniteAdeleRing (𝓞 F) F) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w)
        ((A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i) ∈ S.Uloc w)
  (hU : ∀ i (γ : (G.lev i).Γ), A.gamI i γ ∈ UJ (σ : E →+* E) J)
theorem smul_colSpan (i : G.comp) (γ : (G.lev i).Γ) (L : G.P.Tup) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) (v : Fin G.P.nV) :
    (G.lev i).smul γ L v = colSpan (G.P.W v)
      (((G.lev i).act v γ * g v : GL (Fin (G.P.m + 1)) (G.P.Qq v)) : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) := by
  show (L v).map _ = _
  rw [hL v, colSpan_map]
  rfl
include H hW hH hbad hA hΓ hU in

theorem fix_mem (i : G.comp) (L : G.P.Tup) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hx : A.IsPt i g x.1) (γ : (G.lev i).Γ) (hfix : (G.lev i).smul γ L = L) :
    x.1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1 ∈ S.U := by
  obtain ⟨κ, hκ⟩ := awayEx_of H S hΓ i γ
  have hx' := A.isPt_smul hA i g x.1 κ.1 hx γ hκ
  have hL' : ∀ v, L v = colSpan (G.P.W v)
      (((G.lev i).act v γ * g v : GL (Fin (G.P.m + 1)) (G.P.Qq v)) : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) := by
    intro v
    rw [← smul_colSpan i γ L g hL v, hfix]
  have hm : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1 * κ.1⁻¹ ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (bc_mem (hU i γ)) x.2) (Subgroup.inv_mem _ (U_le κ.2))
  obtain ⟨κ', e, -⟩ := ptOne_of S hW hH hbad i L g _ x ⟨_, hm⟩ hL hL' hx hx'
  have e2 : x.1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1 = κ'.1 * κ.1 := by
    have e' : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1 * κ.1⁻¹ = x.1 * κ'.1 := e
    calc x.1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1
        = x.1⁻¹ * (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1 * κ.1⁻¹) * κ.1 := by group
      _ = κ'.1 * κ.1 := by rw [e']; group
  rw [e2]
  exact S.U.mul_mem κ'.2 κ.2
theorem conj_mem (x y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (γ₀ d : GL (Fin n) E) (κ₀ : S.U)
    (e : x = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀.1)
    (hd : x⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) d * x ∈ S.U) :
    y⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ₀⁻¹ * d * γ₀) * y ∈ S.U := by
  subst e
  have : y⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ₀⁻¹ * d * γ₀) * y =
      κ₀.1 * ((bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀.1)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) d *
        (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀.1)) * κ₀.1⁻¹ := by
    rw [map_mul, map_mul, map_inv]; group
  rw [this]
  exact S.U.mul_mem (S.U.mul_mem κ₀.2 hd) (S.U.inv_mem κ₀.2)
theorem conj_mem' (x y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (γ₀ d : GL (Fin n) E) (κ₀ : S.U)
    (e : x = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀.1)
    (hd : y⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) d * y ∈ S.U) :
    x⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ₀ * d * γ₀⁻¹) * x ∈ S.U := by
  subst e
  have : (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀.1)⁻¹ *
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ₀ * d * γ₀⁻¹) *
      (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀.1) =
      κ₀.1⁻¹ * (y⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) d * y) * κ₀.1 := by
    rw [map_mul, map_mul, map_inv]; group
  rw [this]
  exact S.U.mul_mem (S.U.mul_mem (S.U.inv_mem κ₀.2) hd) κ₀.2
def stabConj (x y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (γ₀ : GL (Fin n) E) (hγ₀ : γ₀ ∈ UJ (σ : E →+* E) J) (κ₀ : S.U)
    (e : x = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀.1) : StabAt S x ≃ StabAt S y where
  toFun δ := ⟨γ₀⁻¹ * δ.1 * γ₀, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hγ₀) δ.2.1) hγ₀,
    conj_mem x y γ₀ δ.1 κ₀ e δ.2.2⟩
  invFun δ := ⟨γ₀ * δ.1 * γ₀⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hγ₀ δ.2.1) (Subgroup.inv_mem _ hγ₀),
    conj_mem' x y γ₀ δ.1 κ₀ e δ.2.2⟩
  left_inv δ := Subtype.ext (by show γ₀ * (γ₀⁻¹ * δ.1 * γ₀) * γ₀⁻¹ = δ.1; group)
  right_inv δ := Subtype.ext (by show γ₀⁻¹ * (γ₀ * δ.1 * γ₀⁻¹) * γ₀ = δ.1; group)
def stabCls {cl : Type} {stab : cl → Type} [∀ c, Group (stab c)] (y : cl → UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (stabI : ∀ c, stab c →* UJ (σ : E →+* E) J) (hinj : ∀ c, Function.Injective (stabI c))
    (hrange : ∀ c (γ : UJ (σ : E →+* E) J), γ ∈ (stabI c).range ↔
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ.1 ∈ S.U.map (MulAut.conj (y c).1).toMonoidHom) (c : cl) :
    stab c ≃ StabAt S (y c).1 :=
  Equiv.ofBijective (fun s => ⟨(stabI c s).1, (stabI c s).2,
      (mem_map_conj S.U _ _).1 ((hrange c (stabI c s)).1 ⟨s, rfl⟩)⟩)
    ⟨fun a b hab => hinj c (Subtype.ext (congrArg (fun z : StabAt S (y c).1 => z.1) hab)), fun δ => by
      obtain ⟨s, hs⟩ := (hrange c ⟨δ.1, δ.2.1⟩).2 ((mem_map_conj S.U _ _).2 δ.2.2)
      exact ⟨s, Subtype.ext (show (stabI c s).1 = δ.1 from congrArg Subtype.val hs)⟩⟩
end Stab
end Gen
section LocJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w hg)} {Lv : Levels Fl} {i : ℕ}
  (hi : i + 1 ≤ D.R.m) {cmp : Type} [Fintype cmp] {em : cmp → Lv.compS i}
  {Lb : Submodule (𝓞 D.host.E) (Fin (D.sp.X (i + 1)).rank → D.host.E)}
  {Uloc : ∀ v : HeightOneSpectrum (𝓞 D.host.F),
    Subgroup (GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F))}
  {ψ : awayG D.sp.cm.sig (D.sp.X (i + 1)).gram Uloc (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ}
  {eps : UJ (D.sp.cm.sig : D.host.E →+* D.host.E) (D.sp.X (i + 1)).gram →* (D.gat u w hg).Oˣ}
  (t : GChartTie (X.g u w hg) Lv i em (D.sp.X (i + 1)).gram Lb Uloc ψ eps)
  (B : GL (Fin (D.sp.X (i + 1)).rank) D.host.E)
  {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  (S : StepLevel D.host.F D.host.E (sigD D) (gramN D (i + 1) hi) T D.R.f bad)
def HypTJC : Prop :=
  ∀ (w' : HeightOneSpectrum (𝓞 D.host.F)) (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal)
    (x : GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] w'.adicCompletion D.host.F)), x ∈ Uloc w' →
    (∀ a b, (((t.fr w' h)⁻¹ * bc ((RingHom.fst _ _).comp ((X.g u w hg).spl w' h).toRingHom) x * t.fr w' h :
      GL (Fin (D.sp.X (i + 1)).rank) _) : Matrix (Fin (D.sp.X (i + 1)).rank) (Fin (D.sp.X (i + 1)).rank) _) a b ∈
        w'.adicCompletionIntegers D.host.F) ∧
    ∀ a b, ((((t.fr w' h)⁻¹ * bc ((RingHom.fst _ _).comp ((X.g u w hg).spl w' h).toRingHom) x * t.fr w' h)⁻¹ :
      GL (Fin (D.sp.X (i + 1)).rank) _) : Matrix (Fin (D.sp.X (i + 1)).rank) (Fin (D.sp.X (i + 1)).rank) _) a b ∈
        w'.adicCompletionIntegers D.host.F
end LocJ
section Mu
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
def ClsPt (K : KerLabelsMu Tw u μ w h Lv) (st : ∀ j (hj : j + 1 ≤ D.R.m), StepIn (Tw.fm u μ) (j + 1) hj (gatJ Lv (j + 1))) : Prop :=
  ∀ j (hj : j + 1 ≤ D.R.m) (β : (st j hj).Ch) (a : (st j hj).cmpt β) (L : (Fl.Pj (j + 1)).Tup)
    (g : ∀ v, GL (Fin ((Fl.Pj (j + 1)).m + 1)) ((Fl.Pj (j + 1)).Qq v)),
    (∀ v, L v = colSpan ((Fl.Pj (j + 1)).W v) (g v : Matrix (Fin ((Fl.Pj (j + 1)).m + 1)) (Fin ((Fl.Pj (j + 1)).m + 1))
      ((Fl.Pj (j + 1)).Qq v))) →
    ∀ (c : {c // (st j hj).chOf c = β}) (γ₀ : GL (Fin (D.R.N (j + 1))) D.host.E) (κ₀ : ((st j hj).K β).lev.U),
      γ₀ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D (j + 1) hj) →
      ((st j hj).loc β).IsPt a g
        (bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ₀ * (((st j hj).K β).y c).1 * κ₀.1) →
      K.cls (j + 1) ((st j hj).eC ⟨β, a⟩) L = c.1
end Mu
end Formalism.MainNotions.G.CmpJ.PStabEq
end



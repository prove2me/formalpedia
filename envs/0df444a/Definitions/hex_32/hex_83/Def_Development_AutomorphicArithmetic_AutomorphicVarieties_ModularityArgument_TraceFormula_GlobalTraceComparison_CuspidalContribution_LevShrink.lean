-- Prove2me | Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:47:35.19911+00:00
-- url     : https://prove2.me/theorems/32836e55-0409-504d-a7a4-fbdd7e12a799
-- title:
--   Lev Shrink
-- statement:
--   Definitions and structural lemmas for Lev Shrink, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/LevShrink.lean

import Definitions.hex_c8.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_StableBlock
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun
open PositivityTheory.Rg.BcB.SpectralAccumulation (TypeB HasType InfBdd)
open GroundTheory.Automorphic.AutomorphicForm (constantTerm)
open UpperTheory.V.Cj.S (Pl HasCap fL res BddS Ix opIx Act2 tOp)
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
structure Lev (bad : Set (Pl E)) (K : Subgroup (GL (Fin N) (Af E))) : Prop where
  isOpen : IsOpen (K : Set (GL (Fin N) (Af E)))
  int : ∀ u ∈ K, ∀ w, GeneralLinearGroup.map (pLoc E w) u ∈ KGL w N
  loc : ∀ w ∉ bad, ∀ k ∈ KGL w N, locGL E N w k ∈ K
structure EigT (bad : Set (Pl E)) (K : Subgroup (GL (Fin N) (Af E))) (W : Submodule ℂ (Kinf E N → ℂ)) (φ : Sm E N)
    (m : (E →+* ℂ) → Multiset ℂ) (B : Pl E → Multiset ℂˣ) : Prop where
  ne : φ ≠ 0
  aut : IsAutForm φ
  ty : TypeB K W φ
  cap : HasCap φ m
  sat : ∀ w ∉ bad, IsSatVecGL w (fL N w) φ (B w)
def MTo (m : ℕ → (E →+* ℂ) → Multiset ℂ) (m₀ : (E →+* ℂ) → Multiset ℂ) : Prop :=
  ∀ τ (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, Multiset.Rel (fun x y => ‖x - y‖ ≤ ε) (m k τ) (m₀ τ)
def STo (q n : ℕ) (B : ℕ → Multiset ℂˣ) (C : Multiset ℂˣ) : Prop :=
  ∀ i : ℕ, Tendsto (fun k => satEig q n (B k) i) atTop (𝓝 (satEig q n C i))
def Excl (X : Set (CuspSub E N)) (φ : Sm E N) : Prop :=
  ∀ π ∈ X, ∀ ψ ∈ π.V, ∀ z : ℂ, ¬ ∀ g, φ.1 g = ψ.1 g * Complex.exp (z * PositivityTheory.Rg.BcB.logAbs g.val.det)
def Read (bad : Set (Pl E)) (K : Subgroup (GL (Fin N) (Af E))) (W : Submodule ℂ (Kinf E N → ℂ)) (m₀ : (E →+* ℂ) → Multiset ℂ)
    (X : Set (CuspSub E N)) (P : Sm E N → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (D : J → CD E N) (C : J → Pl E → Multiset ℂˣ),
    (∀ j, (∀ π ∈ X, ¬ (D j).Has π) ∧ ∀ w ∉ bad, (D j).Sat w (C j w)) ∧
    ∀ (φ : ℕ → Sm E N) (m : ℕ → (E →+* ℂ) → Multiset ℂ) (B : ℕ → Pl E → Multiset ℂˣ),
      (∀ k, EigT bad K W (φ k) (m k) (B k) ∧ P (φ k)) → MTo m m₀ →
      ∃ (j : J) (s : ℕ → ℕ), StrictMono s ∧ ∀ w ∉ bad, STo (qV E w) N (fun k => B (s k) w) (C j w)
end
def LevShrink : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (bad : Set (Pl E))
  (K : Subgroup (GL (Fin N) (Af E))), IsOpen (K : Set (GL (Fin N) (Af E))) → (∀ w ∉ bad, ∀ k ∈ KGL w N, locGL E N w k ∈ K) →
    ∃ K' ≤ K, Lev bad K' ∧ ∀ c : GL (Fin N) (Af E), (∀ w, GeneralLinearGroup.map (pLoc E w) c ∈ KGL w N) → ∀ u ∈ K', c⁻¹ * u * c ∈ K'
def TypeSat : Prop := ∀ (G : Type) [Group G] (W : Submodule ℂ (G → ℂ)), FiniteDimensional ℂ W →
  ∃ W' : Submodule ℂ (G → ℂ), FiniteDimensional ℂ W' ∧ ∀ f : G → ℂ, (∀ a, (fun k => f (a * k)) ∈ W) → ∀ b, (fun k => f (k * b)) ∈ W'
def IwaT : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r s : ℕ) (bad : Set (Pl E))
  (K : Subgroup (GL (Fin (r + s)) (Af E))) (W : Submodule ℂ (Kinf E (r + s) → ℂ)), Lev bad K → FiniteDimensional ℂ W →
    ∃ (K' : Subgroup (GL (Fin (r + s)) (Af E))) (W' : Submodule ℂ (Kinf E (r + s) → ℂ)), Lev bad K' ∧ FiniteDimensional ℂ W' ∧ ∀ φ m B, EigT bad K W φ m B → (∃ g, constantTerm r φ.1 g ≠ 0) →
      ∃ φ', EigT bad K' W' φ' m B ∧ ∃ x y, res (constantTerm r φ'.1) x y ≠ 0
def SliceT : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r s : ℕ) (bad : Set (Pl E))
  (K : Subgroup (GL (Fin (r + s)) (Af E))) (W : Submodule ℂ (Kinf E (r + s) → ℂ)), Lev bad K → FiniteDimensional ℂ W →
    ∃ (K₁ : Subgroup (GL (Fin r) (Af E))) (W₁ : Submodule ℂ (Kinf E r → ℂ)) (K₂ : Subgroup (GL (Fin s) (Af E)))
      (W₂ : Submodule ℂ (Kinf E s → ℂ)), Lev bad K₁ ∧ FiniteDimensional ℂ W₁ ∧ Lev bad K₂ ∧ FiniteDimensional ℂ W₂ ∧
      ∀ φ : Sm E (r + s), IsAutForm φ → TypeB K W φ →
        (∀ y (f : Sm E r), (f.1 = fun x => res (constantTerm r φ.1) x y) → TypeB K₁ W₁ f) ∧
        ∀ x (f : Sm E s), f.1 = res (constantTerm r φ.1) x → TypeB K₂ W₂ f
def StabT : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (bad : Set (Pl E))
  (K : Subgroup (GL (Fin N) (Af E))) (W : Submodule ℂ (Kinf E N → ℂ)), Lev bad K → FiniteDimensional ℂ W →
    ∀ S : Submodule ℂ (Sm E N), BddS S → (∀ φ ∈ S, TypeB K W φ) → ∃ V : Submodule ℂ (Sm E N), S ≤ V ∧ FiniteDimensional ℂ V ∧
      (∀ φ ∈ V, IsAutForm φ ∧ TypeB K W φ) ∧ (∀ w ∉ bad, V ≤ fixed (fL N w) (KGL w N)) ∧ ∀ i : Ix N bad, ∀ φ ∈ V, opIx i φ ∈ V
def StepT : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r s : ℕ) (bad : Set (Pl E))
  (K : Subgroup (GL (Fin (r + s)) (Af E))) (W : Submodule ℂ (Kinf E (r + s) → ℂ)), Lev bad K → FiniteDimensional ℂ W →
    ∃ (K₁ : Subgroup (GL (Fin r) (Af E))) (W₁ : Submodule ℂ (Kinf E r → ℂ)) (K₂ : Subgroup (GL (Fin s) (Af E)))
      (W₂ : Submodule ℂ (Kinf E s → ℂ)), Lev bad K₁ ∧ FiniteDimensional ℂ W₁ ∧ Lev bad K₂ ∧ FiniteDimensional ℂ W₂ ∧
      ∀ φ m B, EigT bad K W φ m B → (∃ g, constantTerm r φ.1 g ≠ 0) → ∃ φ₁ φ₂ m₁ m₂ B₁ B₂,
        EigT bad K₁ W₁ φ₁ m₁ B₁ ∧ EigT bad K₂ W₂ φ₂ m₂ B₂ ∧
        (∀ t, m t = (m₁ t).map (· + ((-((s : ℝ) / 2) : ℝ) : ℂ)) + (m₂ t).map (· + (((r : ℝ) / 2 : ℝ) : ℂ))) ∧
        ∀ ν ν' : HChar E, ν.IsAbsPow (-((s : ℝ) / 2)) → ν'.IsAbsPow ((r : ℝ) / 2) →
          ∀ w ∉ bad, B w = (B₁ w).map (· * ν.val w) + (B₂ w).map (· * ν'.val w)
def CuspMem : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ), 1 ≤ N → ∀ (bad : Set (Pl E)), bad.Finite →
  ∀ K W (φ : Sm E N) m B, EigT bad K W φ m B → IsCuspForm φ →
    ∃ π : CuspSub E N, φ ∈ π.V ∧ (∀ t, π.HasInfChar t (m t)) ∧ ∀ w ∉ bad, (CG.mk π).HasSat w (B w)
def CuspFin : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ), 1 ≤ N → ∀ (K : Subgroup (GL (Fin N) (Af E)))
  (W : Submodule ℂ (Kinf E N → ℂ)) (R : ℝ), IsOpen (K : Set (GL (Fin N) (Af E))) → FiniteDimensional ℂ W →
    {π : CuspSub E N | GlobalTheory.DiscSpec.IsNormalised π ∧ HasType K W π.V ∧ InfBdd R π.V}.Finite
def NormTw : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ), 1 ≤ N → ∀ (bad : Set (Pl E)) K W, Lev bad K →
  ∀ (π : CuspSub E N) (φ : Sm E N) (m : (E →+* ℂ) → Multiset ℂ), φ ∈ π.V → φ ≠ 0 → TypeB K W φ → (∀ t, π.HasInfChar t (m t)) →
    ∃ (π₀ : CuspSub E N) (z : ℂ), GlobalTheory.DiscSpec.IsNormalised π₀ ∧ π = π₀.twist (Model.absC E z) ∧ HasType K W π₀.V ∧
      (∀ t, π₀.HasInfChar t ((m t).map (· - z))) ∧ ∑ t, (m t).sum = (N : ℂ) * (Fintype.card (E →+* ℂ) : ℂ) * z ∧
      ∃ ψ ∈ π₀.V, ∃ z' : ℂ, ∀ g, φ.1 g = ψ.1 g * Complex.exp (z' * PositivityTheory.Rg.BcB.logAbs g.val.det)
def NormUniq : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ), 1 ≤ N → ∀ (π π₀ : CuspSub E N) (z : ℂ),
  (∀ ψ ∈ π.V, ∀ t g, ψ.1 (splitCentre E N t * g) = ψ.1 g) → GlobalTheory.DiscSpec.IsNormalised π₀ →
    CG.mk (π₀.twist (Model.absC E z)) = CG.mk π → π₀ = π
def SatComb : Prop :=
  (∀ (q n : ℕ) (B : Multiset ℂˣ) (c : ℕ → ℂˣ) (c₀ : ℂˣ), Tendsto (fun k => (c k : ℂ)) atTop (𝓝 (c₀ : ℂ)) →
    STo q n (fun k => B.map (· * c k)) (B.map (· * c₀))) ∧
  ∀ (q r s : ℕ) (B₁ B₂ : ℕ → Multiset ℂˣ) (C₁ C₂ : Multiset ℂˣ) (α β : ℂˣ), q ≠ 0 → STo q r B₁ C₁ → STo q s B₂ C₂ →
    STo q (r + s) (fun k => (B₁ k).map (· * α) + (B₂ k).map (· * β)) (C₁.map (· * α) + C₂.map (· * β))
def SplitLim : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (m₀ : (E →+* ℂ) → Multiset ℂ) (α β : ℂ),
  ∃ T : Finset (((E →+* ℂ) → Multiset ℂ) × ((E →+* ℂ) → Multiset ℂ)), ∀ m m₁ m₂ : ℕ → (E →+* ℂ) → Multiset ℂ,
    (∀ k t, m k t = (m₁ k t).map (· + α) + (m₂ k t).map (· + β)) → MTo m m₀ →
    ∃ p ∈ T, ∃ s : ℕ → ℕ, StrictMono s ∧ MTo (fun k => m₁ (s k)) p.1 ∧ MTo (fun k => m₂ (s k)) p.2
def CDAdd : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r s : ℕ) (D₁ : CD E r) (D₂ : CD E s) (ν ν' : HChar E),
  1 ≤ r → 1 ≤ s → ∃ D : CD E (r + s), (∀ π : CuspSub E (r + s), ¬ D.Has π) ∧ ∀ w B₁ B₂, ν.UnrAt w → ν'.UnrAt w → D₁.Sat w B₁ →
    D₂.Sat w B₂ → D.Sat w (B₁.map (· * ν.val w) + B₂.map (· * ν'.val w))
def CuspCase : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ), 1 ≤ N → ∀ (bad : Set (Pl E)) (K : Subgroup (GL (Fin N) (Af E)))
  (W : Submodule ℂ (Kinf E N → ℂ)) m₀ (X : Set (CuspSub E N)), bad.Finite → Lev bad K → FiniteDimensional ℂ W →
    (∀ π ∈ X, ∀ ψ ∈ π.V, ∀ t g, ψ.1 (splitCentre E N t * g) = ψ.1 g) → Read bad K W m₀ X fun φ => IsCuspForm φ ∧ Excl X φ
def CtCase : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r s : ℕ), 1 ≤ r → 1 ≤ s → ∀ bad : Set (Pl E),
  (∀ K (W : Submodule ℂ (Kinf E r → ℂ)) m₀, Lev bad K → FiniteDimensional ℂ W → Read (N := r) bad K W m₀ ∅ fun _ => True) →
  (∀ K (W : Submodule ℂ (Kinf E s → ℂ)) m₀, Lev bad K → FiniteDimensional ℂ W → Read (N := s) bad K W m₀ ∅ fun _ => True) →
  ∀ K (W : Submodule ℂ (Kinf E (r + s) → ℂ)) m₀ X, Lev bad K → FiniteDimensional ℂ W → Read (N := r + s) bad K W m₀ X fun φ => ∃ g, constantTerm r φ.1 g ≠ 0
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp



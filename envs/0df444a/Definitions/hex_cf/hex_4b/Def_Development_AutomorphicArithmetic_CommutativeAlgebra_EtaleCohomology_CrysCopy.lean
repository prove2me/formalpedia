-- Prove2me | Definitions.hex_cf.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrysCopy
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrysCopy
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:32:46.377487+00:00
-- url     : https://prove2.me/theorems/cf4b3c92-92de-590e-86e3-4a712ef1043d
-- title:
--   Crys Copy
-- statement:
--   Definitions and structural lemmas for Crys Copy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/CrysCopy.lean

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_HeckeCl
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_5a.hex_d7.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.Pst TensorProduct Module Matrix CrystallineSemistableComparison
open GlobalTheory.GalV (HTower)
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.Int.Geo UpperTheory.Gal.Seam
def CongBC : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (L : Type) [Field L]
    (H : HTower E) (θ : H.Γ → L) (w : HeightOneSpectrum (𝓞 E)), ((l : ℕ) : 𝓞 E) ∈ w.asIdeal → ∀ (n : ℕ) (ϑ : ℕ → L), CongAt H θ w n ϑ →
    ∀ (A : ValuationSubring Ω), IsPlaceOver A w → ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
      (Bw : LocBridge l E Ω (Dec (F := E) A) O), Induces Bw →
      ∃ (_ : IsDomain ↥(OK l Bw.Kw.1)) (_ : IsDiscreteValuationRing ↥(OK l Bw.Kw.1)), 0 < resDeg l w ∧ normV w = l ^ resDeg l w ∧
        Nat.card (IsLocalRing.ResidueField ↥(OK l Bw.Kw.1)) = l ^ resDeg l w ∧
        ∃ C : Cover (bcAlong H (kOf Bw)) θ ↥(OK l Bw.Kw.1), C.Onto ∧ C.Cong l (resDeg l w) n ϑ
def CrysCopy : Prop := SmoothModelCrystalline → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
  ∀ (K : FinExt l) (M : Model l K.1), M.Sm → ∀ (j a : ℕ) (b : Basis (Fin a) ℚ_[l] (M.V j)),
    ∃ ρ : Representation ℚ_[l] ↥(GK K) (Fin a → ℚ_[l]), (∀ g v, ρ g (b.equivFun v) = b.equivFun (M.act j g v)) ∧ IsCrys (P.PD K) ρ
def GeoLoc : Prop := Br.FinAll → SmoothModelCrystalline → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
  ∀ (K : FinExt l) [IsDomain ↥(OK l K.1)] [IsDiscreteValuationRing ↥(OK l K.1)] (f : ℕ), 0 < f →
    Nat.card (IsLocalRing.ResidueField ↥(OK l K.1)) = l ^ f → ∀ (H : HTower ↥K.1) (θ : H.Γ → Om l), Nice H →
    ∀ (C : Cover H θ ↥(OK l K.1)), C.Onto → ∀ (n : ℕ) (ϑ : ℕ → Om l), C.Cong l f n ϑ →
    ∀ (a : ℕ) (ρ₁ : (PadicAlgCl l ≃ₐ[↥K.1] PadicAlgCl l) →* GL (Fin a) (Om l)), IsMat l H (PadicAlgCl l) (Om l) θ ρ₁ →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[l] V) (_ : Module.Finite ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK K) V)
      (T : ℕ → End ℚ_[l] V) (b : (Fin a → Om l) →ₗ[Om l] Om l ⊗[ℚ_[l]] V), IsCrys (P.PD K) ρ ∧ AnnD (σCr P K) (ψCr P f) (l ^ f) n ρ T ∧
      Function.Injective b ∧ (∀ (g : ↥(GK K)) x, b ((ρ₁ (IntermediateField.fixingSubgroupEquiv K.1 g) : Matrix (Fin a) (Fin a) (Om l)) *ᵥ x) =
        (ρ g).baseChange (Om l) (b x)) ∧ ∀ j ≤ n, ∀ x, (T j).baseChange (Om l) (b x) = ϑ j • b x
end UpperTheory.Ru.crystallineComparison



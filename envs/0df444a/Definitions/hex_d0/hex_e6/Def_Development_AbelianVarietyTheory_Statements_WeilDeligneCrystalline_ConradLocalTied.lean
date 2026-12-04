-- Prove2me | Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ConradLocalTied
-- name    : Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ConradLocalTied
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:47:01.336993+00:00
-- url     : https://prove2.me/theorems/d0e6c343-76ac-5a32-b5e0-a0839d8c0d6d
-- title:
--   Conrad Local Tied
-- statement:
--   Definitions and structural lemmas for Conrad Local Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/WeilDeligneCrystalline/ConradLocalTied.lean

import Mathlib
import Definitions.hex_6e.hex_c6.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_ConradLocalTiedness
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.PY
def ConradLocalTied : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
    (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
      (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O),
      GlobalTheory.Pst.Induces Bw → ∀ (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a →
      ∀ (LL : FinExt l) (ψ : ↥(Dec (F := E) A) →* GL (Fin 1) ↥LL.1), Continuous (ent ψ) →
      (∀ g, ‖ent ψ g‖ = 1) →
      ∀ m : {j : w.adicCompletion E →+* Qbar l // Continuous j} → ℤ,
        (∀ x : (w.adicCompletion E)ˣ, algChar w m (x : w.adicCompletion E) ∈ LL.1) →
        (∀ σ : Weil h, IsUnitAt w (a σ) → ent ψ ⟨σ, Weil_le_Dec h σ.2⟩ = algChar w m ((a σ)⁻¹ : (w.adicCompletion E)ˣ)) →
        Bw.IsCrysE P LL ψ ∧
        (∀ (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL.1) (j : {j : w.adicCompletion E →+* Qbar l // Continuous j}),
          (∀ x : E, j.1 (algebraMap E (w.adicCompletion E) x) = ((τ' ⟨Bw.j (algebraMap E Ω x), Bw.j_E x⟩ : ↥LL.1) : Qbar l)) →
          ∀ n : ℤ, Bw.multE P LL ψ τ' n = if n = -m j then 1 else 0) ∧
        ∀ (π : (w.adicCompletion E)ˣ) (σπ : Weil h), IsUnifAt w π → a σπ = π⁻¹ →
        ∀ x ∈ Dcris (P.PD Bw.Kw) (Bw.repE LL ψ),
          ∃ c : ↥LL.1, (c : Qbar l) = (ent ψ ⟨σπ, Weil_le_Dec h σπ.2⟩)⁻¹ * algChar w m (π : w.adicCompletion E) ∧
            (phiVB P (LL := ↥LL.1) ^ GlobalTheory.Pst.resDeg l w) x = c • x
end GlobalTheory.PY
end



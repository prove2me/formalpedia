-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.redM_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:14.27826+00:00
-- url     : https://prove2.me/submissions/2451146c-5abe-41a3-b1a2-8667a1aaae2c

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2.TypeLev
theorem _root_.solution {σ : E →ₐ[F] E} {gp : Fin 2 → ℕ} (G : GLoc F E σ gp) (j : Fin 2) (v : HeightOneSpectrum (𝓞 F))
    (h : (gp j : 𝓞 F) ∈ v.asIdeal) {w : HeightOneSpectrum (𝓞 E)} (ρ : Formalism.L2.Herm.intAf F E →+* v.adicCompletionIntegers F)
    (e : (𝓞 E ⧸ w.asIdeal) ≃+* kv F v)
    (hρ : ∀ s, ((ρ s : v.adicCompletionIntegers F) : v.adicCompletion F) = G.phi j v h (prV (E := E) v s.1))
    (he : ∀ s, IsLocalRing.residue _ (ρ s) = e (resS F w s)) (d : GL (Fin n) (v.adicCompletionIntegers F))
    (z : St (1 : GL (Fin n) (AfE F E))) :
    redM F v (G.mat j v h (bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) d) (bc (prV (E := E) v) z.1)) =
      ((bc (IsLocalRing.residue _) d)⁻¹ * bc e.toRingHom (redAt 1 w z) * bc (IsLocalRing.residue _) d : GL (Fin n) (kv F v)).1 := by
  obtain ⟨y, hy, hr⟩ := St_one_int z.2
  have e1 : bc (G.phi j v h) (bc (prV (E := E) v) z.1) =
      bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) (bc ρ y) := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    show G.phi j v h (prV (E := E) v (z.1.1 a b)) = ((ρ (y.1 a b) : v.adicCompletionIntegers F) : v.adicCompletion F)
    rw [hρ, hy]
  have e2 : bc e.toRingHom (redAt 1 w z) = bc (IsLocalRing.residue _) (bc ρ y) := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    show e ((redAt 1 w ⟨z.1, z.2⟩).1 a b) = IsLocalRing.residue _ (ρ (y.1 a b))
    rw [hr, he]
  rw [GLoc.mat, e1, e2, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]
  exact Formalism.L2.G.redM_bc v _
end GlobalTheory.Mem.Col2.TypeLev

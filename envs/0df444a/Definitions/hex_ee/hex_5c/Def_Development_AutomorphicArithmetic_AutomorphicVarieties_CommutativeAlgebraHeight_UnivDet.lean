-- Prove2me | Definitions.hex_ee.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UnivDet
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UnivDet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:47:50.309563+00:00
-- url     : https://prove2.me/theorems/ee5cae59-33de-50e6-96e6-af7b01a48494
-- title:
--   Univ Det
-- statement:
--   Definitions and structural lemmas for Univ Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/UnivDet.lean

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_16.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UQuot
import Definitions.hex_1f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DiffTwoNatural
import Definitions.hex_80.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ClosureIdeal
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLimitOfSuccessiveDiffMemFiltration
import Theorems.hex_ab.hex_a6.Thm_UpperTheory_V_Alg_co_mvps
import Theorems.hex_45.hex_0f.Thm_UpperTheory_V_CA_coord_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
noncomputable section
variable {O : Type} [CommRing O] [IsLocalRing O] {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] {Dbar : GDet n (ResidueField O) G}
  {σ : Type} (s : σ → ℕ × G) {A A' : Type} [CommRing A] [Algebra O A] [IsCO O A] [CommRing A'] [Algebra O A'] [IsCO O A']
def cst (x : ResidueField O) : O := (residue_surjective x).choose
omit [TopologicalSpace G] [IsLocalRing O] [IsCO O A] [IsCO O A'] in
theorem coord_mapA (D : GDet n A G) (f : A →ₐ[O] A') (t : ℕ × G) :
    coord (D.map (f : A →+* A')) t = f (coord D t) := coord_map D _ t
def IsEv (Dbar : GDet n (ResidueField O) G) (D : GDet n A G) (F : MvPowerSeries σ O →ₐ[O] A) : Prop :=
  ∀ t : σ, F (MvPowerSeries.X t) = coord D (s t) - algebraMap O A (cst (coord Dbar (s t)))
def Gen (O : Type) [CommRing O] [IsLocalRing O] [Algebra O A] (D : GDet n A G) : Prop :=
  ∀ f f' : A →ₐ[O] DualNumber (ResidueField O), (∀ t, f (coord D t) = f' (coord D t)) → f = f'
omit [TopologicalSpace G] in
theorem IsEv.map {D : GDet n A G} {F : MvPowerSeries σ O →ₐ[O] A} (h : IsEv s Dbar D F)
    (f : A →ₐ[O] A') : IsEv s Dbar (D.map (f : A →+* A')) (f.comp F) := fun t => by
  rw [AlgHom.comp_apply, h t, map_sub, AlgHom.commutes, coord_mapA]
variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Finite σ]
instance : IsCO O (MvPowerSeries σ O) := co_mvps O O _
def Seps (Dbar : GDet n (ResidueField O) G) [IsCO O (DualNumber (ResidueField O))] (s : σ → ℕ × G) : Prop :=
  ∀ D D' : GDet n (DualNumber (ResidueField O)) G, IsDef O Dbar D → IsDef O Dbar D' →
    (∀ t, coord D (s t) = coord D' (s t)) → D = D'
variable [IsCO O (DualNumber (ResidueField O))]
end



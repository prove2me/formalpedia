-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_dense_driver_specifications_part
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T00:28:56.238572+00:00
-- url     : https://prove2.me/submissions/152e782e-10d5-440b-aa81-39d40ab81bd9

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
import Theorems.hex_a5.hex_ce.Thm_AdaptiveRefresh_Main_Reduction_scheduler_parameter_specifications
import Theorems.hex_de.hex_5d.Thm_AdaptiveRefresh_Main_Reduction_scheduler_terminal_event_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_3a.hex_be.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_entry_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

set_option linter.defProp false in
private abbrev scheduler_birth_guarantee_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.1

set_option linter.defProp false in
private abbrev scheduler_run_of_concrete_failures := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev birthSampler_uniform_budgets := @scheduler_birth_guarantee_specifications.2.2

set_option linter.defProp false in
private abbrev scheduler_resource_bound_specifications := @scheduler_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev bernsteinResourceBounds_positive := @scheduler_resource_bound_specifications.2.2.1

set_option linter.defProp false in
private abbrev bernsteinResourceBounds_size := @scheduler_resource_bound_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerConductance_spec := @scheduler_parameter_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_accuracy_inv_bound := @scheduler_parameter_specifications.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_choose_decomposer := @scheduler_parameter_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_success_of_local_failures := @scheduler_terminal_event_specifications.{0}.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_entry := @scheduler_initialized_entry_specifications.2

private theorem bernsteinSampler_uniform_rates (C K samplingK exponent : ℕ) (confidence : ℝ)
    (positiveC : 1 ≤ C) (positiveK : 1 ≤ K) :
    ∃ sizeRate workRate : ℝ, 0 < sizeRate ∧ 0 < workRate ∧
      ∀ labels m birth : ℕ, max 2 birth ≤ (max 2 m)^exponent → ∀ ε : ℝ, 0 < ε →
        let b := capacityBits (max 2 m)
        let B := RAMImplementation.sampledTransferBounds (samplingK*b^2) ((b : ℝ)*confidence)
        let η := schedulerAccuracy C (schedulerConductance K m) ε
        let rate := ⌈workRate*logCapacity m^88*ε⁻¹^4⌉₊
        sizeBudget B labels birth η ≤ sizeRate*logCapacity m^4*η⁻¹^2*labels ∧
        initBudget B labels birth η ≤ (rate : ℝ)*(2+labels+birth) ∧
        ∀ j : ℕ, updateBudget B birth j η ≤ (rate : ℝ)*(j+1) := by
  obtain ⟨size,work,hs,hw,uniform⟩ := birthSampler_uniform_budgets samplingK exponent confidence
  have hC : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  let scale := additiveScaleConstant C K
  have scalePos : 0 < scale := by unfold scale additiveScaleConstant capacityLogFactor; positivity
  refine ⟨size,work*scale^4,hs,by positivity,?_⟩
  intro labels m birth room ε hε
  let η := schedulerAccuracy C (schedulerConductance K m) ε
  have phi := (schedulerConductance_spec hK m).1
  have accuracy : 0 < η := by unfold η schedulerAccuracy; positivity
  obtain ⟨sz,init,_⟩ := uniform labels m birth 0 room η accuracy
  have invBound : η⁻¹ ≤ scale*logCapacity m^20*ε⁻¹ := scheduler_accuracy_inv_bound hC hK hε m
  let realRate := work*scale^4*logCapacity m^88*ε⁻¹^4
  have rate : work*logCapacity m^8*η⁻¹^4 ≤ realRate := by
    calc
      _ ≤ work*logCapacity m^8*(scale*logCapacity m^20*ε⁻¹)^4 := by gcongr
      _ = realRate := by dsimp [realRate]; ring
  have round := rate.trans (Nat.le_ceil realRate)
  refine ⟨by simpa [mul_assoc,mul_left_comm,mul_comm] using sz,?_,?_⟩
  · apply init.trans
    calc
      _ = (work*logCapacity m^8*η⁻¹^4)*(1+labels+birth) := by ring
      _ ≤ (⌈realRate⌉₊ : ℝ)*(1+labels+birth) := mul_le_mul_of_nonneg_right round (by positivity)
      _ ≤ _ := by gcongr <;> norm_num
  · intro j
    have update := (uniform labels m birth j room η accuracy).2.2
    apply update.trans
    calc
      _ = (work*logCapacity m^8*η⁻¹^4)*(j+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right round (by positivity)

private theorem bernsteinScheduledDriver_of_frames
    (scheduled : ℕ → ℕ → ℕ → ℕ → OnlineProgram → OnlineProgram)
    (reference : BernsteinSamplerReference)
    (execution : ∀ (h : ℕ) (c : ℝ), 0 < c → ∀ (P : OnlineProgram) (C K : ℕ),
      1 ≤ C → 1 ≤ K → SchedulerDecomposerGuarantee P C K h (c+1) →
      ∃ d : ℕ, ∃ dPos : 1 ≤ d, ∀ samplingK : ℕ, 1 ≤ samplingK →
        ∃ (B : ResourceBounds) (sizeRate : ℝ), PositiveBounds B ∧ 0 ≤ sizeRate ∧
          ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
            0 < n → n < m → 0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m →
            WeightBound 0 n G → UnweightedInput G → T ≤ (n+m+2)^h → Measurable S →
            let slots := bernsteinSlotCount d m
            let root := bernsteinRootSlot d m dPos
            let φ := schedulerConductance K m
            let η := schedulerAccuracy C φ ε
            let A := sizeRate*logCapacity m^4*η⁻¹^2
            let sampler := configurableAdditiveProgram 2000 2001
            let program := scheduled C K samplingK d P
            let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
            let coordinator := entry+schedulerBodyLength P+schedulerBodyLength sampler
            let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry P sampler)
              (schedulerRegisters P sampler) schedulerRetireHandler schedulerReconcileHandler
            let pieceEntry := entry+schedulerBodyLength P
            A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε ∧
            ∀ tapes : Fin (slots+1) → BucketTape,
              (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
              SuccessfulDecomposition P C φ n m T G
                (schedulerInducedStrategy slots coordinator loc.child loc.resume program n m T ε G S tapes root)
                (tapes root) →
              (∀ slot, tapes ∉ bernsteinChildBad slots pieceEntry coordinator loc.child loc.resume samplingK
                n m T program ε (c+1+(d : ℝ)) η G S slot) →
              Nonempty (BernsteinFramePath slots program B C φ ε A n m T G S tapes)) :
    BernsteinScheduledDriver scheduled := by
  intro h c hc decomposer C K hC hK guarantee
  obtain ⟨d,dPos,run⟩ := execution h c hc decomposer C K hC hK guarantee
  obtain ⟨samplingK,samplingPos,accuracy⟩ := reference (c+1+(d : ℝ)) (by positivity)
  obtain ⟨B,sizeRate,bounds,sizePos,run⟩ := run samplingK samplingPos
  refine ⟨samplingK,d,B,bounds,?_⟩
  intro n m T ε G S hn dense epos esmall valid cap weight unit horizon measurable
  let slots := bernsteinSlotCount d m
  let root := bernsteinRootSlot d m dPos
  let φ := schedulerConductance K m
  let η := schedulerAccuracy C φ ε
  let A := sizeRate*logCapacity m^4*η⁻¹^2
  let sampler := configurableAdditiveProgram 2000 2001
  let program := scheduled C K samplingK d decomposer
  let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
  let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength sampler
  let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer sampler)
    (schedulerRegisters decomposer sampler) schedulerRetireHandler schedulerReconcileHandler
  let pieceEntry := entry+schedulerBodyLength decomposer
  have positiveC : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have positiveK : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have conductance := schedulerConductance_spec positiveK m
  have posφ : 0 < φ := conductance.1
  have posη : 0 < η := by dsimp [η,schedulerAccuracy]; positivity
  have smallη : η < 1/2 := by
    have lowerC : 1 ≤ (C : ℝ) := by exact_mod_cast hC
    have lowerK : 1 ≤ (K : ℝ) := by exact_mod_cast hK
    have lowerLog : 1 ≤ logCapacity m := by
      unfold logCapacity
      exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega)))
    have denom : 1 ≤ (K : ℝ)*logCapacity m^4 := by
      simpa using mul_le_mul lowerK (by simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) lowerLog 4)
        (show (0 : ℝ) ≤ 1 by norm_num) positiveK.le
    have upperΦ : φ ≤ 1 := conductance.2.trans ((inv_le_one₀ (by positivity)).mpr denom)
    have power : φ^5 ≤ 1 := by simpa using pow_le_pow_left₀ posφ.le upperΦ 5
    have product : ε*φ^5 ≤ ε := by simpa using mul_le_mul_of_nonneg_left power epos.le
    unfold η schedulerAccuracy
    apply (div_lt_iff₀ (show 0 < 2*(C : ℝ)^2 by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr lowerC) (by positivity : 0 ≤ (C : ℝ)+1)]
  have activation : slots+1 ≤ (max 2 m)^d := by
    have growth : 0 < (max 2 m)^d := by positivity
    dsimp [slots,bernsteinSlotCount]
    omega
  obtain ⟨size,path⟩ := run n m T ε G S hn dense epos esmall valid cap weight unit horizon measurable
  exact scheduler_run_of_concrete_failures program decomposer B slots d pieceEntry coordinator
    loc.child loc.resume samplingK n m T root ε c C φ η A G S measurable activation samplingPos hc.le
    positiveC posφ epos.le posη smallη (by dsimp [A]; positivity) size
    (fun D measured => guarantee n m T G D valid cap unit horizon measured) accuracy path

private theorem bernsteinInitialized_driver_from_execution (reference : BernsteinSamplerReference)
    (run : BernsteinInitializedExecution) :
    BernsteinScheduledDriver bernsteinInitializedSchedulerProgram := by
  apply bernsteinScheduledDriver_of_frames _ reference
  intro h c positive P C K posC posK _
  let kappa : ℕ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  let exponent : ℕ := C*kappa^3+3*h+24
  let d : ℕ := 2*exponent+2
  let confidence := c+1+(d : ℝ)
  have dPos : 1 ≤ d := by dsimp [d]; omega
  refine ⟨d,dPos,?_⟩
  intro samplingK samplingPos
  obtain ⟨sizeRate,nativeRate,sizePos,nativePos,sampler⟩ := bernsteinSampler_uniform_rates C K samplingK exponent
    confidence posC posK
  let child := configurableAdditiveProgram 2000 2001
  let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
  let regs := schedulerRegisters P child
  let targets := schedulerReturnTargets entry P child
  let rate := 131072*(regs.length+targets.length+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
  let B := bernsteinResourceBounds C K sizeRate (rate*(2*(C : ℝ)*kappa+1)) rate ((C : ℝ)*kappa^3) 99 90
  have cPos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have kPos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have ratePos : 0 < rate := by unfold rate capacityLogFactor; positivity
  refine ⟨B,sizeRate,bernsteinResourceBounds_positive cPos kPos sizePos (by positivity) ratePos (by positivity) 99 90,
    sizePos.le,?_⟩
  intro n m T ε G S hn dense eps small valid cap weight unit horizon measurable
  refine ⟨bernsteinResourceBounds_size C K sizeRate _ rate _ ε cPos kPos sizePos eps 99 90 n m,?_⟩
  exact run h c P C K positive posC posK samplingK samplingPos sizeRate nativeRate sizePos nativePos sampler
    n m T ε G S hn dense eps small valid cap weight unit horizon measurable

private theorem bernstein59_dense_of_installed_execution (reference : BernsteinSamplerReference)
    (execution : BernsteinInitializedExecution) :
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler := by
  let driver := bernsteinInitialized_driver_from_execution reference execution
  intro h58 _ h c hc
  obtain ⟨P,C,K,hC,hK,decomp⟩ := scheduler_choose_decomposer h58 h (c+1) (by linarith)
  obtain ⟨samplingK,d,B,bounds,runs⟩ := driver h c hc P C K hC hK decomp
  obtain ⟨dense,entry⟩ := bernsteinInitializedScheduler_entry C K samplingK d P
  refine ⟨dense,B,bounds,?_⟩
  intro n m T ε G S hn denseInput epos esmall valid capacity weight unit horizon measurable
  obtain ⟨run⟩ := runs n m T ε G S hn denseInput epos esmall valid capacity weight unit horizon measurable
  rw [entry]
  exact scheduler_success_of_local_failures _ _ _ _ _ _ _ _ _ measurable
    run.activationBound run.badDecomposition run.badChild run.measurableChild
    run.decompositionBound run.childSections run.checkpointPath

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

theorem solution :
  (∀ (C K samplingK exponent : ℕ) (confidence : ℝ)
    (positiveC : 1 ≤ C) (positiveK : 1 ≤ K),
    ∃ sizeRate workRate : ℝ, 0 < sizeRate ∧ 0 < workRate ∧
      ∀ labels m birth : ℕ, max 2 birth ≤ (max 2 m)^exponent → ∀ ε : ℝ, 0 < ε →
        let b := capacityBits (max 2 m)
        let B := RAMImplementation.sampledTransferBounds (samplingK*b^2) ((b : ℝ)*confidence)
        let η := schedulerAccuracy C (schedulerConductance K m) ε
        let rate := ⌈workRate*logCapacity m^88*ε⁻¹^4⌉₊
        sizeBudget B labels birth η ≤ sizeRate*logCapacity m^4*η⁻¹^2*labels ∧
        initBudget B labels birth η ≤ (rate : ℝ)*(2+labels+birth) ∧
        ∀ j : ℕ, updateBudget B birth j η ≤ (rate : ℝ)*(j+1)) ∧
  (∀ (scheduled : ℕ → ℕ → ℕ → ℕ → OnlineProgram → OnlineProgram)
    (reference : BernsteinSamplerReference)
    (execution : ∀ (h : ℕ) (c : ℝ), 0 < c → ∀ (P : OnlineProgram) (C K : ℕ),
      1 ≤ C → 1 ≤ K → SchedulerDecomposerGuarantee P C K h (c+1) →
      ∃ d : ℕ, ∃ dPos : 1 ≤ d, ∀ samplingK : ℕ, 1 ≤ samplingK →
        ∃ (B : ResourceBounds) (sizeRate : ℝ), PositiveBounds B ∧ 0 ≤ sizeRate ∧
          ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
            0 < n → n < m → 0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m →
            WeightBound 0 n G → UnweightedInput G → T ≤ (n+m+2)^h → Measurable S →
            let slots := bernsteinSlotCount d m
            let root := bernsteinRootSlot d m dPos
            let φ := schedulerConductance K m
            let η := schedulerAccuracy C φ ε
            let A := sizeRate*logCapacity m^4*η⁻¹^2
            let sampler := configurableAdditiveProgram 2000 2001
            let program := scheduled C K samplingK d P
            let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
            let coordinator := entry+schedulerBodyLength P+schedulerBodyLength sampler
            let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry P sampler)
              (schedulerRegisters P sampler) schedulerRetireHandler schedulerReconcileHandler
            let pieceEntry := entry+schedulerBodyLength P
            A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε ∧
            ∀ tapes : Fin (slots+1) → BucketTape,
              (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
              SuccessfulDecomposition P C φ n m T G
                (schedulerInducedStrategy slots coordinator loc.child loc.resume program n m T ε G S tapes root)
                (tapes root) →
              (∀ slot, tapes ∉ bernsteinChildBad slots pieceEntry coordinator loc.child loc.resume samplingK
                n m T program ε (c+1+(d : ℝ)) η G S slot) →
              Nonempty (BernsteinFramePath slots program B C φ ε A n m T G S tapes)),
    BernsteinScheduledDriver scheduled) ∧
  (∀ (reference : BernsteinSamplerReference)
    (run : BernsteinInitializedExecution),
    BernsteinScheduledDriver bernsteinInitializedSchedulerProgram) ∧
  (∀ (reference : BernsteinSamplerReference)
    (execution : BernsteinInitializedExecution),
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler) :=
  ⟨@bernsteinSampler_uniform_rates,
    @bernsteinScheduledDriver_of_frames,
    @bernsteinInitialized_driver_from_execution,
    @bernstein59_dense_of_installed_execution⟩

#print axioms solution
